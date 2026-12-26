(** Sémantique riscv-coq utilisée par le théorème de bout en bout.
    [stepf] est un pas de [Run.run1 RV32IM] sur la machine [riscv.Platform.Minimal] ([None] : échec du modèle).  Le théorème du
    compilateur bedrock2 porte sur la machine à métriques ([MetricMinimal]) ; [runsTo_steps] et [stepsM_stepsRM] ramènent son
    exécution à une suite de [stepf].  L'instance [MetricPrimitives] de [MetricMinimal] est prouvée ici (celle de riscv-coq
    n'a pas de preuve). *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ coqutil.Z.Lia.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Import OStateOperations.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.Primitives riscv.Spec.MetricPrimitives riscv.Spec.LeakageOfInstr.
Require Import riscv.Platform.RiscvMachine riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Platform.MetricLogging riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimal.
Require riscv.Spec.ExecuteI riscv.Spec.ExecuteI64 riscv.Spec.ExecuteM riscv.Spec.ExecuteM64 riscv.Spec.ExecuteCSR.
Require riscv.Spec.CSRSpec riscv.Spec.CSRGetSet.
Require compiler.FlatToRiscvCommon.
Open Scope Z_scope. Open Scope bool_scope.

Section PR.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte}.
  Context {Registers: map.map Register word}.

  Instance e2e_mcomp_sat_spec: mcomp_sat_spec MetricMinimalMetricPrimitivesParams.
  Proof.
    constructor.
    - intros A B s post m f. simpl. unfold computation_with_answer_satisfies. split.
      + intros (mid & (a & s1 & E & Hm) & Hf). destruct (Hf a s1 Hm) as (b & s2 & E2 & P).
        exists b, s2. split; [|exact P]. simpl. rewrite E. exact E2.
      + intros (b & s2 & E & P). simpl in E. destruct (m s) as [ [a|] s1 ] eqn:Em; [|discriminate].
        exists (fun a' s' => a' = a /\ s' = s1). split.
        * exists a, s1. auto.
        * intros a' s' (-> & ->). exists b, s2. auto.
    - intros A s post a. simpl. unfold computation_with_answer_satisfies. split.
      + intros P. exists a, s. split; [reflexivity|exact P].
      + intros (a' & s' & E & P). simpl in E. inversion E; subst. exact P.
  Qed.

  Lemma lift_sat{B: Type} fl (f: OState RiscvMachine B) (initialL: MetricRiscvMachine)
        (post: B -> MetricRiscvMachine -> Prop):
    computation_with_answer_satisfies f initialL.(getMachine)
      (fun b m => post b (mkMetricRiscvMachine m (fl initialL.(getMetrics)))) ->
    computation_with_answer_satisfies (liftL0 fl f) initialL post.
  Proof.
    destruct initialL as [m mc]. simpl. intros (a & s' & E & P).
    exists a, (mkMetricRiscvMachine s' (fl mc)). split; [|exact P].
    unfold liftL0. simpl. rewrite E. reflexivity.
  Qed.

  Lemma lift_sane{B: Type} fl (f: OState RiscvMachine B):
    Primitives.mcomp_sane (p := MinimalPrimitivesParams) f ->
    mcomp_sane (p := MetricMinimalMetricPrimitivesParams) (liftL0 fl f).
  Proof.
    unfold Primitives.mcomp_sane, mcomp_sane. intros S st post _ H.
    destruct st as [m mc]. simpl in *.
    destruct H as (a & s' & E & P). unfold liftL0 in E. simpl in E.
    destruct (f m) as [o s0] eqn:Ef. inversion E. subst o s'. clear E.
    specialize (S m (fun a0 s1 => a0 = a /\ s1 = s0) I).
    assert (Hs: computation_with_answer_satisfies f m (fun a0 s1 => a0 = a /\ s1 = s0)).
    { exists a, s0. auto. }
    specialize (S Hs). destruct S as [_ (a1 & s1 & E1 & ((Ha & Hs1) & (diff & Hd)) & _)].
    rewrite Ef in E1. inversion E1. subst a1 s1. clear E1.
    split.
    - exists a, (mkMetricRiscvMachine s0 (fl mc)). auto.
    - exists a, (mkMetricRiscvMachine s0 (fl mc)). split.
      + unfold liftL0. simpl. rewrite Ef. reflexivity.
      + split; [split; [exact P|]|exact I].
        simpl. exists diff. exact Hd.
  Qed.

  Instance e2e_PR_sane: @MetricPrimitivesSane width BW Registers Mem (OState (@MetricRiscvMachine width BW Registers Mem)) (OState_Monad _) IsMetricRiscvMachineWithLeakage (@MetricMinimalMetricPrimitivesParams width BW Mem Registers).
  Proof.
    constructor.
    - intros. apply lift_sane. refine (@Primitives.getRegister_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.setRegister_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.loadByte_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.loadHalf_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.loadWord_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.loadDouble_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.storeByte_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _ _).
    - intros. apply lift_sane. refine (@Primitives.storeHalf_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _ _).
    - intros. apply lift_sane. refine (@Primitives.storeWord_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _ _).
    - intros. apply lift_sane. refine (@Primitives.storeDouble_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _ _).
    - intros. apply lift_sane. refine (@Primitives.makeReservation_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.clearReservation_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.checkReservation_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.getCSRField_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.setCSRField_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.getPrivMode_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane).
    - intros. apply lift_sane. refine (@Primitives.setPrivMode_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.fence_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.leakEvent_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.getPC_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane).
    - intros. apply lift_sane. refine (@Primitives.setPC_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.endCycleNormal_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane).
    - intros. apply lift_sane. refine (@Primitives.endCycleEarly_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
  Qed.

  Instance e2e_PR: @MetricPrimitives width BW Registers Mem (OState (@MetricRiscvMachine width BW Registers Mem)) (OState_Monad _) IsMetricRiscvMachineWithLeakage (@MetricMinimalMetricPrimitivesParams width BW Mem Registers).
  Proof.
    constructor.
    1: exact e2e_mcomp_sat_spec.
    1: exact e2e_PR_sane.
    - intros [m mc] x post H; apply (lift_sat id);
      exact (@Primitives.spec_getRegister _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m x (fun u m' => post u (mkMetricRiscvMachine m' mc)) H).
    - intros [m mc] x v post H; apply (lift_sat id);
      exact (@Primitives.spec_setRegister _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m x v (fun u m' => post u (mkMetricRiscvMachine m' mc)) H).
    - unfold spec_load.
      intros [m mc] addr kind post H; apply (lift_sat (addMetricLoads 1));
      exact (@Primitives.spec_loadByte _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricLoads 1) mc))) H).
    - unfold spec_load.
      intros [m mc] addr kind post H; apply (lift_sat (addMetricLoads 1));
      exact (@Primitives.spec_loadHalf _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricLoads 1) mc))) H).
    - unfold spec_load.
      intros [m mc] addr kind post H; apply (lift_sat (addMetricLoads 1));
      exact (@Primitives.spec_loadWord _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricLoads 1) mc))) H).
    - unfold spec_load.
      intros [m mc] addr kind post H; apply (lift_sat (addMetricLoads 1));
      exact (@Primitives.spec_loadDouble _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricLoads 1) mc))) H).
    - unfold spec_store.
      intros [m mc] addr v kind post H; apply (lift_sat (addMetricStores 1));
      exact (@Primitives.spec_storeByte _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr v kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricStores 1) mc))) H).
    - unfold spec_store.
      intros [m mc] addr v kind post H; apply (lift_sat (addMetricStores 1));
      exact (@Primitives.spec_storeHalf _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr v kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricStores 1) mc))) H).
    - unfold spec_store.
      intros [m mc] addr v kind post H; apply (lift_sat (addMetricStores 1));
      exact (@Primitives.spec_storeWord _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr v kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricStores 1) mc))) H).
    - unfold spec_store.
      intros [m mc] addr v kind post H; apply (lift_sat (addMetricStores 1));
      exact (@Primitives.spec_storeDouble _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr v kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricStores 1) mc))) H).
    - intros [m mc] post H; apply (lift_sat id);
      exact (@Primitives.spec_getPC _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m (fun u m' => post u (mkMetricRiscvMachine m' mc)) H).
    - intros [m mc] v post H; apply (lift_sat (addMetricJumps 1));
      exact (@Primitives.spec_setPC _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m v (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricJumps 1) mc))) H).
    - intros [m mc] post H; apply (lift_sat (addMetricInstructions 1));
      exact (@Primitives.spec_endCycleNormal _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricInstructions 1) mc))) H).
    - intros [m mc] post e H; apply (lift_sat id);
      exact (@Primitives.spec_leakEvent _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m (fun u m' => post u (mkMetricRiscvMachine m' mc)) e H).
  Qed.
End PR.

(** * Instances RV32 et passage à la machine [Minimal] *)
#[global] Instance mem32 : map.map (bits 32) Init.Byte.byte := SortedListWord.map 32 byte.
#[global] Instance mem32_ok : map.ok mem32 := SortedListWord.ok 32 byte.
#[global] Instance regs32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
#[global] Instance regs32_ok : map.ok regs32 := SortedListZ.ok _.
#[global] Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.

Definition RM : Type := @RiscvMachine 32 regs32 mem32 _.
Definition MRM : Type := @MetricRiscvMachine 32 _ regs32 mem32.

#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.

(** Un pas du modèle riscv-coq ; [None] : échec du modèle (instruction interdite, mémoire absente, adresse non exécutable). *)
Definition stepf (m : RM) : option RM :=
  match (Run.run1 RV32IM : OState RM unit) m with (Some _, m') => Some m' | (None, _) => None end.

(** [n] pas consécutifs. *)
Fixpoint steps (n : nat) (m : RM) : option RM :=
  match n with
  | O => Some m
  | S n' => match stepf m with Some m1 => steps n' m1 | None => None end
  end.

Definition Proj {A} (cM : OState MRM A) (c : OState RM A) : Prop :=
  forall m r m', cM m = (r, m') -> c (getMachine m) = (r, getMachine m').

Lemma Proj_Return {A} (a : A) : Proj (Return a) (Return a).
Proof. intros m r m' H. cbn in H |- *. inversion H; subst. reflexivity. Qed.

Lemma Proj_Bind {A B} (cM : OState MRM A) (c : OState RM A) (fM : A -> OState MRM B) (f : A -> OState RM B) :
  Proj cM c -> (forall a, Proj (fM a) (f a)) -> Proj (Bind cM fM) (Bind c f).
Proof.
  intros Hc Hf m r m' H. cbn in H |- *.
  destruct (cM m) as [ [a|] m1 ] eqn:E.
  - rewrite (Hc _ _ _ E). exact (Hf a _ _ _ H).
  - inversion H; subst. rewrite (Hc _ _ _ E). reflexivity.
Qed.

Lemma Proj_liftL0 {B} fl (f : OState RM B) : Proj (liftL0 fl f) f.
Proof.
  intros m r m' H. unfold liftL0 in H. destruct (f (getMachine m)) as [ob s'] eqn:E.
  inversion H; subst. cbn. first [reflexivity | exact E].
Qed.

(** Toute primitive de [MetricMinimal] est un [liftL] d'une primitive de [Minimal]. *)
Ltac pl := exact (Proj_liftL0 _ _).
Lemma Proj_translate a b c : Proj (@Spec.Machine.translate (OState MRM) (bits 32) _ _ _ _ a b c) (@Spec.Machine.translate (OState RM) (bits 32) _ _ _ _ a b c).
Proof. intros m r m' H. cbn in H |- *. inversion H; subst. reflexivity. Qed.
Lemma Proj_flushTLB : Proj (@Spec.Machine.flushTLB (OState MRM) (bits 32) _ _ _ _) (@Spec.Machine.flushTLB (OState RM) (bits 32) _ _ _ _).
Proof. intros m r m' H. cbn in H |- *. inversion H; subst. reflexivity. Qed.

(** Déplie l'interprétation d'une instruction jusqu'aux primitives. *)
Ltac gunf := cbv beta iota zeta delta [Execute.execute ExecuteI.execute ExecuteI64.execute ExecuteM.execute ExecuteM64.execute
  ExecuteCSR.execute ExecuteCSR.checkPermissions Spec.Machine.getXLEN Spec.Machine.raiseException Spec.Machine.raiseExceptionWithInfo Monads.when CSRSpec.getCSR CSRSpec.setCSR
  CSRGetSet.getCSR CSRGetSet.setCSR CSRGetSet.getCSR_SStatus CSRGetSet.setCSR_SStatus LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_M64
  LeakageOfInstr.leakage_of_instr_M LeakageOfInstr.leakage_of_instr_I64 LeakageOfInstr.leakage_of_instr_I].
Ltac proj :=
  match goal with
  | |- Proj (Bind _ _) _ => apply Proj_Bind; [ proj | let a := fresh "a" in intros a; proj ]
  | |- Proj (Return _) _ => apply Proj_Return
  | |- Proj (Spec.Machine.getRegister _) _ => pl
  | |- Proj (Spec.Machine.setRegister _ _) _ => pl
  | |- Proj Spec.Machine.getPC _ => pl
  | |- Proj (Spec.Machine.setPC _) _ => pl
  | |- Proj (Spec.Machine.loadByte _ _) _ => pl
  | |- Proj (Spec.Machine.loadHalf _ _) _ => pl
  | |- Proj (Spec.Machine.loadWord _ _) _ => pl
  | |- Proj (Spec.Machine.loadDouble _ _) _ => pl
  | |- Proj (Spec.Machine.storeByte _ _ _) _ => pl
  | |- Proj (Spec.Machine.storeHalf _ _ _) _ => pl
  | |- Proj (Spec.Machine.storeWord _ _ _) _ => pl
  | |- Proj (Spec.Machine.storeDouble _ _ _) _ => pl
  | |- Proj Spec.Machine.endCycleNormal _ => pl
  | |- Proj (Spec.Machine.endCycleEarly _) _ => pl
  | |- Proj (Spec.Machine.getCSRField _) _ => pl
  | |- Proj (Spec.Machine.setCSRField _ _) _ => pl
  | |- Proj Spec.Machine.getPrivMode _ => pl
  | |- Proj (Spec.Machine.setPrivMode _) _ => pl
  | |- Proj (Spec.Machine.fence _ _) _ => pl
  | |- Proj (Spec.Machine.translate _ _ _) _ => apply Proj_translate
  | |- Proj Spec.Machine.flushTLB _ => apply Proj_flushTLB
  | |- Proj Spec.Machine.getCSR_Time _ => cbv [Spec.Machine.getCSR_Time Spec.Machine.DefaultRiscvState]; gunf; proj
  | |- Proj Spec.Machine.getCSR_Cycle _ => cbv [Spec.Machine.getCSR_Cycle Spec.Machine.DefaultRiscvState]; gunf; proj
  | |- Proj Spec.Machine.getCSR_InstRet _ => cbv [Spec.Machine.getCSR_InstRet Spec.Machine.DefaultRiscvState]; gunf; proj
  | |- Proj (Spec.Machine.makeReservation _) _ => pl
  | |- Proj (Spec.Machine.clearReservation _) _ => pl
  | |- Proj (Spec.Machine.checkReservation _) _ => pl
  | |- Proj (leakEvent _) _ => pl
  | |- Proj (match ?x with _ => _ end) _ => destruct x; proj
  | |- ?g => idtac "STUCK" g; fail
  end.

Definition run1M : OState MRM unit := (Run.run1 (width := 32) RV32IM : OState MRM unit).
Lemma Proj_run1 : Proj run1M (Run.run1 RV32IM : OState RM unit).
Proof.
  unfold run1M, Run.run1.
  apply Proj_Bind; [pl | intros pc].
  apply Proj_Bind; [pl | intros u1].
  apply Proj_Bind; [pl | intros inst]. cbv zeta.
  apply Proj_Bind; [ gunf; proj | intros le ].
  apply Proj_Bind; [pl | intros u2].
  apply Proj_Bind; [ gunf; proj | intros u3 ].
  pl.
Qed.

(** Le [runsTo] du compilateur donne une exécution de [n] pas de la machine [Minimal] : [Run.run1] est une fonction. *)
Lemma runsTo_steps (P : MRM -> Prop) (m : MRM) :
  FlatToRiscvCommon.runsTo (iset := RV32IM) (width := 32) (M := OState MRM) m P ->
  exists n m', steps n (getMachine m) = Some (getMachine m') /\ P m'.
Proof.
  unfold FlatToRiscvCommon.runsTo. intros H.
  induction H as [m0 P0 HP | m0 P0 midset Hstep Hrest IH].
  - exists 0%nat, m0. split; [reflexivity | exact HP].
  - cbn in Hstep. destruct Hstep as (a & s' & E & Hmid).
    destruct (IH s' Hmid) as (n & m' & Hn & HP).
    exists (S n), m'. split; [|exact HP].
    assert (E' : run1M m0 = (Some a, s')) by exact E.
    cbn [steps]. unfold stepf. rewrite (Proj_run1 _ _ _ E'). exact Hn.
Qed.
