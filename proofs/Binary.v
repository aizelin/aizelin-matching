(** Partie commune des théorèmes sur le code machine : le binaire RV32IM produit par le compilateur prouvé de bedrock2,
    exécuté par la sémantique riscv-coq ([Machine.steps]), réalise la spécification de source de la fonction appelée
    puis revient à l'appelant.  Théorème : [run_binary].  Le code n'appelle aucun [interact] : la spécification externe
    est vide ([ext0]). *)
From Stdlib Require Import ZArith List String Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord coqutil.Tactics.fwd.
Require Import coqutil.Datatypes.PropSet coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.MetricLogging.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import bedrock2.FE310CSemantics.
Require bedrock2.MetricLeakageSemantics bedrock2.SemanticsRelations.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline compiler.MMIO compiler.LowerPipeline.
Require Import compiler.SeparationLogic compiler.Registers compiler.util.Common.
Require compiler.DivisibleBy4 compiler.RunInstruction coqutil.Word.LittleEndianList.
Require compiler.FlatToRiscvCommon.
Require Import riscv.Spec.Decode riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Utility.Monads riscv.Utility.bverify.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimal.
From AizelinMatching Require Import Machine.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.
#[local] Existing Instance coqutil.Map.SortedListString.map.
#[local] Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).

(** Toutes les instructions sont des instructions RV32IM bien formées. *)
Definition wf_instrs (instrs : list Instruction) : Prop :=
  Forall (fun i => verify i RV32IM \/ valid_InvalidInstruction i) instrs.

(** Par le vérificateur booléen de riscv-coq : un seul calcul pour tout le binaire. *)
Ltac solve_wf_instrs :=
  unfold wf_instrs; apply (bvalidInstructions_valid RV32IM); vm_compute; reflexivity.

(** Les octets du binaire sont la mémoire d'instructions attendue par le compilateur. *)
Lemma bytes_program (instrs : list Instruction) : forall p : word,
  Zmod.unsigned p mod 4 = 0 -> wf_instrs instrs ->
  Lift1Prop.iff1 (ptsto_bytes (mem := mem32) p (instrencode instrs)) (program RV32IM p instrs).
Proof.
  unfold wf_instrs.
  induction instrs as [|i instrs IH]; intros p Hp Hv; [reflexivity|].
  inversion Hv as [|? ? Hi Hrest]; subst.
  unfold program in *. rewrite array_cons.
  rewrite <- IH; [|DivisibleBy4.solve_divisibleBy4|assumption].
  cbn [instrencode flat_map]; fold (instrencode instrs).
  cbv [ptsto_bytes]. rewrite array_append'. Morphisms.f_equiv.
  cbv [ptsto_instr truncated_scalar].
  etransitivity.
  { eapply array1_iff_eq_of_list_word_at; try exact _. rewrite LittleEndianList.length_le_split. lia. }
  rewrite !sep_assoc, !sep_emp_emp, <-sep_emp_True_r; Morphisms.f_equiv; [cancel|].
  apply RunInstruction.iff1_emp. intuition auto.
Qed.

(** * Aucune spécification externe *)
Definition ext0 : @LeakageSemantics.ExtSpec 32 _ mem32 := fun _ _ _ _ _ => False.
#[global] Instance ext0_ok : LeakageSemantics.ext_spec.ok ext0.
Proof.
  split.
  - intros; exfalso; unfold ext0 in *; contradiction.
  - intros t mGive act args post1 post2 H Hx; unfold ext0 in *; exact Hx.
  - intros; unfold ext0 in *; assumption.
Qed.

Lemma compile_ext_call_correct0 : forall resvars extcall argvars,
  @FlatToRiscvCommon.compiles_FlatToRiscv_correctly RV32IM 32 _ regs32 _ compile_ext_call leak_ext_call mem32 _ (OState MRM) _ _ _
    ext0 _ compile_ext_call (FlatImp.SInteract resvars extcall argvars).
Proof.
  intros resvars extcall argvars. unfold FlatToRiscvCommon.compiles_FlatToRiscv_correctly.
  intros e pick ik it imH irH imc post Hexec. exfalso. inversion Hexec; subst.
  unfold ext0 in *; contradiction.
Qed.

(** * Spécification de source d'un appel *)
(** Depuis toute mémoire vérifiant [D], l'appel de [fname] termine sans valeur de retour ni événement, dans une mémoire
    vérifiant [Post]. *)
Definition call_spec (fs : list (string * Syntax.func)) (fname : string) (args : list word) (D Post : mem32 -> Prop) : Prop :=
  forall (pick_sp : PickSp) (kH : leakage) (t : Semantics.trace) (m : mem32), D m ->
  LeakageSemantics.call (ext_spec := ext0) (pick_sp := pick_sp) (map.of_list fs) fname kH t m args
    (fun _ t' m' rets => rets = [] /\ t' = t /\ Post m').

(** * Le théorème sur le binaire *)
Theorem run_binary
  (fs : list (string * Syntax.func)) (instrs : list Instruction) (finfo : list (string * Z)) (req entry : Z) (fname : string)
  (* Compilation (calculée pour chaque programme). *)
  (Hvalid : valid_src_funs fs = true)
  (Hcompile : compile compile_ext_call fs = Success (instrs, finfo, req))
  (Hnodup : NoDup (map fst fs))
  (Hentry : map.get (map.of_list finfo) fname = Some entry)
  (Hentry4 : entry mod 4 = 0)
  (Hwf : wf_instrs instrs)
  (Hlen : Z.of_nat (List.length (instrencode instrs)) <= 2 ^ 32)
  (initial : RM) (p_funcs stack_lo stack_hi ret_addr : word) (args : list word) (D Post R : mem32 -> Prop) :
  call_spec fs fname args D Post ->
  (* Mémoire : le binaire à [p_funcs], la pile, les données [D] et le reste [R], deux à deux disjoints. *)
  (ptsto_bytes p_funcs (instrencode instrs) * mem_available stack_lo stack_hi * D * R)%sep (getMem initial) ->
  (* Chargement : le code est exécutable et aligné. *)
  (forall i, 0 <= i < Z.of_nat (List.length (instrencode instrs)) ->
     In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  (* Pile : au moins [req] mots, taille multiple de 4. *)
  4 * req <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  (* ABI : pc au point d'entrée, ra, sp, arguments dans a0.., les 31 registres définis. *)
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 entry) ->
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi ->
  arg_regs_contain (getRegs initial) args ->
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs initial) r = Some w) ->
  (* Champ fantôme de riscv-coq (trace de fuite), présent. *)
  getTrace initial <> None ->
  exists (n : nat) (final : RM),
    steps n initial = Some final /\
    getPc final = ret_addr /\
    (ptsto_bytes p_funcs (instrencode instrs) * mem_available stack_lo stack_hi * Post * R)%sep (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial.
Proof.
  intros Hcall Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Hargs Hregs Htr.
  destruct (getTrace initial) as [kL|] eqn:EkL; [clear Htr|congruence].
  (* le code en mémoire, vu comme liste d'instructions *)
  pose proof (bytes_program instrs p_funcs Hpf Hwf) as Hiff.
  seprewrite_in Hiff Hmem.
  assert (Hsplit : (program RV32IM p_funcs instrs * mem_available stack_lo stack_hi * R * D)%sep (getMem initial))
    by ecancel_assumption.
  destruct Hsplit as (mrest & mH & Hms & Hrest & HD).
  assert (Hmok : machine_ok (iset := RV32IM) p_funcs stack_lo stack_hi instrs mH R (emp True)
                   (mkMetricRiscvMachine initial riscv.Platform.MetricLogging.EmptyMetricLog)).
  { unfold machine_ok; cbn [getMachine getMem getXAddrs getPc getNextPc getRegs].
    split.
    { exists mrest, mH. split; [exact Hms|]. split; [|reflexivity]. apply sep_emp_True_r. exact Hrest. }
    split.
    { intros a Ha. unfold of_list, elem_of.
      assert (Hc : (program RV32IM p_funcs instrs * emp True)%sep (map.of_list_word_at p_funcs (instrencode instrs))).
      { apply (proj2 (sep_emp_True_r _ _)). apply (proj1 (Hiff _)).
        exact (proj2 (array1_iff_eq_of_list_word_at (map := mem32) p_funcs (instrencode instrs) Hlen _) eq_refl). }
      destruct (Ha _ Hc) as [b Hb]. rewrite map.get_of_list_word_at in Hb; try exact _; try lia.
      pose proof (proj1 (nth_error_Some (instrencode instrs) (Z.to_nat (Zmod.unsigned (Zmod.sub a p_funcs))))
                    ltac:(rewrite Hb; discriminate)) as Hlt.
      pose proof (bits.unsigned_range (Zmod.sub a p_funcs) ltac:(lia)) as Hpos.
      specialize (HX (Zmod.unsigned (Zmod.sub a p_funcs)) ltac:(lia)).
      replace (Zmod.add p_funcs (bits.of_Z 32 (Zmod.unsigned (Zmod.sub a p_funcs)))) with a in HX; [exact HX|].
      rewrite Zmod.of_Z_unsigned. ring. }
    split.
    { rewrite Hpc, Zmod.unsigned_add, bits.unsigned_of_Z.
      assert (D4 : (4 | 2 ^ 32)) by (exists 1073741824; reflexivity).
      rewrite Z.mod_mod_divide by exact D4. rewrite Z.add_mod, Hpf by lia.
      rewrite Z.mod_mod_divide by exact D4. rewrite Hentry4. reflexivity. }
    split; [exact Hnpc|].
    split; [exact Hregs|].
    split; [exact Hsp|exact I]. }
  destruct (@compiler_correct_wp 32 _ mem32 _ ext0 _ _ ext0_ok regs32 (OState MRM) _
    (riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage) (riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams)
    regs32_ok e2e_PR RV32IM _
    compile_ext_call leak_ext_call compile_ext_call_correct0 ltac:(reflexivity)
    fs instrs finfo req fname p_funcs stack_hi ret_addr entry Hvalid Hcompile nil kL) as (f & pick_sp & Run).
  pose proof (Hcall pick_sp nil (getLog initial) mH HD) as Hsrc.
  assert (Hsrc' := SemanticsRelations.metricleakage_to_leakage_call _ _ _ _ _ _ _ Hsrc).
  assert (Hdiv : req <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / Memory.bytes_per_word 32).
  { change (Memory.bytes_per_word 32) with 4. apply Z.div_le_lower_bound; lia. }
  specialize (Run (getLog initial) mH args bedrock2.MetricLogging.EmptyMetricLog _ _ stack_lo R (emp True)
                (mkMetricRiscvMachine initial riscv.Platform.MetricLogging.EmptyMetricLog)
                Hnodup (Hsrc' _) Hentry Hdiv Hstkm Hpc Hra Hrm Hargs eq_refl EkL eq_refl Hmok).
  apply runsTo_steps in Run.
  destruct Run as (n & mf & Hsteps & kH' & mH' & retvals & _ & (mc' & _ & Hpost) & _ & Hod & Hpcf & Hfin).
  destruct Hpost as (_ & Hlog & HP).
  exists n, (getMachine mf).
  split; [exact Hsteps|]. split; [exact Hpcf|].
  split.
  { destruct Hfin as ((mrest' & mH'' & Hms' & Hrest' & <-) & _).
    apply (proj1 (sep_emp_True_r _ _)) in Hrest'.
    assert (Hf : (program RV32IM p_funcs instrs * mem_available stack_lo stack_hi * R * Post)%sep (getMem (getMachine mf)))
      by (exists mrest', mH'; auto).
    seprewrite Hiff. ecancel_assumption. }
  split; [exact Hod|exact Hlog].
Qed.
