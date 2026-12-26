(** Bout en bout, carnet d'ordres : le binaire RV32IM des vingt-quatre fonctions (compilateur prouvé de bedrock2), appelé à
    [book_step] ou [book_run] et exécuté par la sémantique riscv-coq, revient à l'appelant avec en mémoire le carnet, les
    transactions et le résultat de la spécification ([Capacity.step_cap], [Capacity.run_cap]).  Théorèmes :
    [book_step_binary], [book_run_binary] ; témoin : MatchWitness.v. *)
From Stdlib Require Import ZArith List String Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline compiler.MMIO compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.RiscvMachine.
From AizelinMatching Require Import Matching Capacity MatchingImpl InsertImpl CancelImpl MatchCode GlueCode RunCode MemOrd
  GlueSpec RunPure Glue Run MatchLinked MatchSize Machine Binary.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.
#[local] Existing Instance coqutil.Map.SortedListString.map.
#[local] Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).

(** * Le binaire *)
Definition binary_match : list byte := instrencode instrs_match.
Definition offset (f : string) : Z := match map.get (map.of_list finfo_match) f with Some z => z | None => -1 end.
Definition entry_step : Z := Eval vm_compute in offset "book_step".
Definition entry_run : Z := Eval vm_compute in offset "book_run".

Lemma entry_step_ok : map.get (map.of_list finfo_match) "book_step" = Some entry_step.
Proof. vm_compute. reflexivity. Qed.
Lemma entry_run_ok : map.get (map.of_list finfo_match) "book_run" = Some entry_run.
Proof. vm_compute. reflexivity. Qed.
Lemma compile_match : compile compile_ext_call fs_match = Success (instrs_match, finfo_match, req_stack_match).
Proof. vm_compute. reflexivity. Qed.
Lemma valid_match : valid_src_funs fs_match = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodup_match : NoDup (map fst fs_match).
Proof. cbn [fs_match map fst]. repeat constructor; cbn; intuition discriminate. Qed.
Lemma wf_match : wf_instrs instrs_match.
Proof. solve_wf_instrs. Qed.
Lemma binary_match_small : Z.of_nat (List.length (instrencode instrs_match)) <= 2 ^ 32.
Proof. vm_compute. discriminate. Qed.
(** Ces faits calculés suffisent ensuite : sans cela, l'unification développe le compilateur en évaluation paresseuse. *)
#[global] Opaque instrs_match finfo_match req_stack_match.

Theorem match_linked (pick_sp : PickSp) :
  spec_of_book_step (mem := mem32) (ext_spec := ext0) (map.of_list fs_match) /\
  spec_of_book_run (mem := mem32) (ext_spec := ext0) (map.of_list fs_match).
Proof. apply book_linked; reflexivity. Qed.

(** * Mémoire et arguments *)
(** [bk] : deux jeux de 7 pointeurs (côté acheteur, côté vendeur) ; les deux côtés du carnet ([capn] emplacements
    chacun) et leurs compteurs ; transactions [out] ; zone de travail [tmp] ; résultat [res]. *)
Definition book_data (bk bids_p nbp asks_p nap out tmp res : word) (b : book) (SB SA : list ord)
  (pad : list (word * word * word * word)) (x0 x1 x2 x3 r0 r1 r2 r3 : word) : mem32 -> Prop :=
  (wa bk [bids_p; nbp; asks_p; nap; out; tmp; res] *
   wa (Zmod.add bk (bits.of_Z 32 28)) [asks_p; nap; bids_p; nbp; out; tmp; res] *
   wa bids_p (flat_o (rev (bids b) ++ SB)) * wa nbp [W (List.length (bids b))] *
   wa asks_p (flat_o (rev (asks b) ++ SA)) * wa nap [W (List.length (asks b))] *
   wa out (flatw pad) * wa tmp [x0; x1; x2; x3] * wa res [r0; r1; r2; r3])%sep.

Definition step_args (kind side id price qty cap : word) (b : book) (SB SA : list ord)
  (pad : list (word * word * word * word)) (e : event) (capn : nat) : Prop :=
  kind = W (ev_kind e) /\ (ev_kind e <> 2%nat -> side = W (b2n (ev_buy e))) /\ id = W (ev_id e) /\
  (ev_kind e = 0%nat -> price = W (ev_price e)) /\ (ev_kind e <> 2%nat -> qty = W (ev_qty e)) /\ cap = W capn /\
  Inv b /\ Forall ord_ok (bids b) /\ Forall ord_ok (asks b) /\
  (List.length (bids b) + List.length SB = capn)%nat /\ (List.length (asks b) + List.length SA = capn)%nat /\
  Z.of_nat (List.length (bids b)) < 2 ^ 32 /\ Z.of_nat (List.length (asks b)) < 2 ^ 32 /\ Z.of_nat capn < 2 ^ 32 /\
  Z.of_nat (ev_id e) < 2 ^ 32 /\ Z.of_nat (ev_price e) < 2 ^ 32 /\ Z.of_nat (ev_qty e) < 2 ^ 32 /\
  (List.length (bids b) < List.length pad)%nat /\ (List.length (asks b) < List.length pad)%nat.

(** Après [book_step] : carnet, transactions et résultat de [step_cap capn b e]. *)
Definition step_post (bk bids_p nbp asks_p nap out tmp res : word) (b : book) (pad : list (word * word * word * word))
  (e : event) (capn : nat) : mem32 -> Prop := fun m =>
  exists SB' SA' pad' y0 y1 y2 y3,
    (wa bk [bids_p; nbp; asks_p; nap; out; tmp; res] *
     wa (Zmod.add bk (bits.of_Z 32 28)) [asks_p; nap; bids_p; nbp; out; tmp; res] *
     wa bids_p (flat_o (rev (bids (rbook (step_cap capn b e))) ++ SB')) *
     wa nbp [W (List.length (bids (rbook (step_cap capn b e))))] *
     wa asks_p (flat_o (rev (asks (rbook (step_cap capn b e))) ++ SA')) *
     wa nap [W (List.length (asks (rbook (step_cap capn b e))))] *
     wa out (flat_t (rtrades (step_cap capn b e)) ++ flatw pad') * wa tmp [y0; y1; y2; y3] *
     wa res [W (List.length (rtrades (step_cap capn b e))); W (rrested (step_cap capn b e));
             W (rdropped (step_cap capn b e)); W (status_cap capn b e)])%sep m /\
    (List.length (rtrades (step_cap capn b e)) + List.length pad' = List.length pad)%nat /\
    (List.length (bids (rbook (step_cap capn b e))) + List.length SB' = capn)%nat /\
    (List.length (asks (rbook (step_cap capn b e))) + List.length SA' = capn)%nat.

Lemma step_call bk kind side id price qty cap bids_p nbp asks_p nap out tmp res b SB SA pad x0 x1 x2 x3 r0 r1 r2 r3 e capn :
  step_args kind side id price qty cap b SB SA pad e capn ->
  call_spec fs_match "book_step" [bk; kind; side; id; price; qty; cap]
    (book_data bk bids_p nbp asks_p nap out tmp res b SB SA pad x0 x1 x2 x3 r0 r1 r2 r3)
    (step_post bk bids_p nbp asks_p nap out tmp res b pad e capn).
Proof.
  intros A pick_sp kH t m Hm. unfold book_data in Hm.
  destruct (match_linked pick_sp) as [S _].
  eapply LeakageSemantics.weaken_call.
  - eapply (S bk kind side id price qty cap bids_p nbp asks_p nap out tmp res b SB SA pad x0 x1 x2 x3 r0 r1 r2 r3 e capn
              (emp True) kH t m).
    split; [apply (proj2 (sep_emp_True_r _ _)); exact Hm|exact A].
  - cbv beta. intros k' t' m' rets (Hr & Ht & _ & SB' & SA' & pad' & y0 & y1 & y2 & y3 & Hm' & HL).
    split; [exact Hr|]. split; [exact Ht|].
    exists SB', SA', pad', y0, y1, y2, y3. split; [|exact HL]. ecancel_assumption.
Qed.

Definition run_args (n cap : word) (b : book) (SB SA : list ord) (pad : list (word * word * word * word))
  (es : list event) (capn : nat) : Prop :=
  n = W (List.length es) /\ cap = W capn /\
  Inv b /\ Forall ord_ok (bids b) /\ Forall ord_ok (asks b) /\
  (List.length (bids b) + List.length SB = capn)%nat /\ (List.length (asks b) + List.length SA = capn)%nat /\
  Z.of_nat capn < 2 ^ 32 /\ Z.of_nat (List.length es) < 2 ^ 32 /\ Forall ev_ok es /\
  (List.length es * capn + capn < List.length pad)%nat.

(** Après [book_run] : [Run.runst] avec le carnet et les transactions de [run_cap capn b es]. *)
Definition run_post (bk ev bids_p nbp asks_p nap out tmp res : word) (b : book) (pad : list (word * word * word * word))
  (es : list event) (capn : nat) : mem32 -> Prop :=
  runst bk ev out bids_p nbp asks_p nap tmp res pad capn (emp True) es (fst (run_cap capn b es)) (snd (run_cap capn b es)).

Lemma run_call bk ev n cap bids_p nbp asks_p nap out tmp res b SB SA pad x0 x1 x2 x3 r0 r1 r2 r3 es capn :
  run_args n cap b SB SA pad es capn ->
  call_spec fs_match "book_run" [bk; ev; n; cap]
    (book_data bk bids_p nbp asks_p nap out tmp res b SB SA pad x0 x1 x2 x3 r0 r1 r2 r3 * wa ev (flat_evs es))%sep
    (run_post bk ev bids_p nbp asks_p nap out tmp res b pad es capn).
Proof.
  intros A pick_sp kH t m Hm. unfold book_data in Hm.
  destruct (match_linked pick_sp) as [_ S].
  eapply LeakageSemantics.weaken_call.
  - eapply (S bk ev n cap bids_p nbp asks_p nap out tmp res b SB SA pad x0 x1 x2 x3 r0 r1 r2 r3 es capn (emp True) kH t m).
    split; [apply (proj2 (sep_emp_True_r _ _)); exact Hm|exact A].
  - cbv beta. intros k' t' m' rets (Hr & Ht & _ & Hm').
    split; [exact Hr|]. split; [exact Ht|]. exact Hm'.
Qed.

(** * Les théorèmes sur le binaire *)
Theorem book_step_binary
  (initial : RM) (p_funcs stack_lo stack_hi ret_addr bk kind side id price qty cap bids_p nbp asks_p nap out tmp res : word)
  (b : book) (SB SA : list ord) (pad : list (word * word * word * word)) (x0 x1 x2 x3 r0 r1 r2 r3 : word)
  (e : event) (capn : nat) (R : mem32 -> Prop) :
  (ptsto_bytes p_funcs binary_match * mem_available stack_lo stack_hi *
     book_data bk bids_p nbp asks_p nap out tmp res b SB SA pad x0 x1 x2 x3 r0 r1 r2 r3 * R)%sep (getMem initial) ->
  (forall i, 0 <= i < Z.of_nat (List.length binary_match) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  4 * req_stack_match <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 entry_step) ->
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi ->
  map.get (getRegs initial) 10 = Some bk ->
  map.get (getRegs initial) 11 = Some kind ->
  map.get (getRegs initial) 12 = Some side ->
  map.get (getRegs initial) 13 = Some id ->
  map.get (getRegs initial) 14 = Some price ->
  map.get (getRegs initial) 15 = Some qty ->
  map.get (getRegs initial) 16 = Some cap ->
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs initial) r = Some w) ->
  getTrace initial <> None ->
  step_args kind side id price qty cap b SB SA pad e capn ->
  exists (n : nat) (final : RM),
    steps n initial = Some final /\
    getPc final = ret_addr /\
    (ptsto_bytes p_funcs binary_match * mem_available stack_lo stack_hi *
       step_post bk bids_p nbp asks_p nap out tmp res b pad e capn * R)%sep (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial.
Proof.
  intros Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Ha0 Ha1 Ha2 Ha3 Ha4 Ha5 Ha6 Hregs Htr A.
  assert (Hargs : arg_regs_contain (getRegs initial) [bk; kind; side; id; price; qty; cap]).
  { unfold arg_regs_contain. cbn [List.length].
    let x := eval vm_compute in (List.firstn 7 (reg_class.all reg_class.arg))
      in change (List.firstn 7 (reg_class.all reg_class.arg)) with x.
    unfold map.getmany_of_list. cbn [List.map]. rewrite Ha0, Ha1, Ha2, Ha3, Ha4, Ha5, Ha6. reflexivity. }
  exact (run_binary fs_match instrs_match finfo_match req_stack_match entry_step "book_step"
           valid_match compile_match nodup_match entry_step_ok eq_refl wf_match binary_match_small
           initial p_funcs stack_lo stack_hi ret_addr _ _ _ R
           (step_call bk kind side id price qty cap bids_p nbp asks_p nap out tmp res b SB SA pad
              x0 x1 x2 x3 r0 r1 r2 r3 e capn A)
           Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Hargs Hregs Htr).
Qed.

Theorem book_run_binary
  (initial : RM) (p_funcs stack_lo stack_hi ret_addr bk ev n cap bids_p nbp asks_p nap out tmp res : word)
  (b : book) (SB SA : list ord) (pad : list (word * word * word * word)) (x0 x1 x2 x3 r0 r1 r2 r3 : word)
  (es : list event) (capn : nat) (R : mem32 -> Prop) :
  (ptsto_bytes p_funcs binary_match * mem_available stack_lo stack_hi *
     (book_data bk bids_p nbp asks_p nap out tmp res b SB SA pad x0 x1 x2 x3 r0 r1 r2 r3 * wa ev (flat_evs es)) * R)%sep
    (getMem initial) ->
  (forall i, 0 <= i < Z.of_nat (List.length binary_match) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  4 * req_stack_match <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 entry_run) ->
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi ->
  map.get (getRegs initial) 10 = Some bk ->
  map.get (getRegs initial) 11 = Some ev ->
  map.get (getRegs initial) 12 = Some n ->
  map.get (getRegs initial) 13 = Some cap ->
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs initial) r = Some w) ->
  getTrace initial <> None ->
  run_args n cap b SB SA pad es capn ->
  exists (k : nat) (final : RM),
    steps k initial = Some final /\
    getPc final = ret_addr /\
    (ptsto_bytes p_funcs binary_match * mem_available stack_lo stack_hi *
       run_post bk ev bids_p nbp asks_p nap out tmp res b pad es capn * R)%sep (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial.
Proof.
  intros Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Ha0 Ha1 Ha2 Ha3 Hregs Htr A.
  assert (Hargs : arg_regs_contain (getRegs initial) [bk; ev; n; cap]).
  { unfold arg_regs_contain. cbn [List.length].
    let x := eval vm_compute in (List.firstn 4 (reg_class.all reg_class.arg))
      in change (List.firstn 4 (reg_class.all reg_class.arg)) with x.
    unfold map.getmany_of_list. cbn [List.map]. rewrite Ha0, Ha1, Ha2, Ha3. reflexivity. }
  exact (run_binary fs_match instrs_match finfo_match req_stack_match entry_run "book_run"
           valid_match compile_match nodup_match entry_run_ok eq_refl wf_match binary_match_small
           initial p_funcs stack_lo stack_hi ret_addr _ _ _ R
           (run_call bk ev n cap bids_p nbp asks_p nap out tmp res b SB SA pad x0 x1 x2 x3 r0 r1 r2 r3 es capn A)
           Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Hargs Hregs Htr).
Qed.

Print Assumptions book_step_binary.
Print Assumptions book_run_binary.
