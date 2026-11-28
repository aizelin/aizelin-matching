(** Collage des boucles d'appariement, d'insertion, d'annulation et de recherche d'identifiant. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Classes.RelationClasses Bool.
Import ListNotations.
From AizelinMatching Require Import Matching MatchingImpl InsertImpl CancelImpl MatchCode GlueCode MemOrd Tactics Loop MatchStep MatchRun InsertStep CancelStep HasId.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).

Lemma hasf_rev i l : hasf i (rev l) = hasf i l.
Proof. unfold hasf. induction l as [|h t IH]; cbn; [reflexivity|]. rewrite existsb_app, IH. cbn. rewrite orb_false_r, orb_comm. reflexivity. Qed.

Section WithParameters.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_lim_check : spec_of "lim_check" :=
    fnspec! "lim_check" same ns opp no tmp id /
      (L O : list ord) (i : nat) (z : word) R ~> r,
    { requires k tr m := m =* wa same (flat_o (rev L)) * wa opp (flat_o (rev O)) * wa tmp [z] * R /\
        ns = W (List.length L) /\ no = W (List.length O) /\ id = W i /\
        Z.of_nat (List.length L) < 2 ^ 32 /\ Z.of_nat (List.length O) < 2 ^ 32 /\ Z.of_nat i < 2 ^ 32 /\
        Forall ord_ok L /\ Forall ord_ok O;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        (exists z', M =* wa same (flat_o (rev L)) * wa opp (flat_o (rev O)) * wa tmp [z'] * R) /\
        r = W (b2n (hasf i L || hasf i O)) }.

  Lemma lim_check_ok : program_logic_goal_for_function! lim_check.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - ecancel_assumption.
      - unfold ns. rewrite length_rev. reflexivity.
      - reflexivity.
      - rewrite length_rev. assumption.
      - assumption.
      - apply Forall_rev. assumption. }
    intros (-> & -> & (kk & ->) & Hm1).
    seprewrite_in wa1 Hm1. repeat straightline.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - coqutil.Map.SeparationLogic.seprewrite wa1. ecancel_assumption.
      - unfold no. rewrite length_rev. reflexivity.
      - reflexivity.
      - rewrite length_rev. assumption.
      - assumption.
      - apply Forall_rev. assumption. }
    intros (-> & -> & (kk2 & ->) & Hm2).
    seprewrite_in wa1 Hm2. repeat straightline.
    split; [close_trace|].
    split; [eexists; coqutil.Map.SeparationLogic.seprewrite wa1; repeat (match goal with y := _ |- _ => subst y end); ecancel_assumption|].
    repeat (match goal with y := _ |- _ => subst y end).
    rewrite !hasf_rev.
    destruct (hasf i L), (hasf i O); vm_compute; reflexivity.
  Qed.
End WithParameters.
