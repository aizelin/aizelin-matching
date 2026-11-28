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

  Global Instance spec_of_lim_match : spec_of "lim_match" :=
    fnspec! "lim_match" opp nop no out tmp id price qty buy /
      (O OS : list ord) (pad : list (word * word * word * word)) (x0 x1 x2 x3 : word) (isb : bool) (i p q : nat) R,
    { requires k tr m := m =* wa opp (flat_o ((rev O ++ OS)%list)) * wa nop [W (List.length O)] * wa out (flatw pad) *
                           wa tmp [x0; x1; x2; x3] * R /\
        no = W (List.length O) /\ id = W i /\ price = W p /\ qty = W q /\ buy = W (b2n isb) /\
        Z.of_nat (List.length O) < 2 ^ 32 /\ Z.of_nat p < 2 ^ 32 /\ Z.of_nat q < 2 ^ 32 /\
        Forall ord_ok O /\ (List.length O < List.length pad)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists OS' pad' d, M =* wa opp (flat_o ((rev (mopp (match_ (cross_of isb p) i q O)) ++ OS')%list)) *
          wa nop [W (List.length (mopp (match_ (cross_of isb p) i q O)))] *
          wa out ((flat_t (mts (match_ (cross_of isb p) i q O)) ++ flatw pad')%list) *
          wa tmp [W (mq (match_ (cross_of isb p) i q O)); W (List.length (mts (match_ (cross_of isb p) i q O)));
                  W (b2n d); W (List.length O - List.length (mopp (match_ (cross_of isb p) i q O)))] * R /\
        (List.length (mts (match_ (cross_of isb p) i q O)) + List.length pad' = List.length pad)%nat }.

  Lemma lim_match_ok : program_logic_goal_for_function! lim_match.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa4 Hm. seprewrite_in wa1 Hm.
    repeat straightline.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
      - unfold stm. cbn [sq scur sacc sdone spops]. wa_goal. repeat (match goal with y := _ |- _ => subst y end). cbn [List.length b2n].
        change (W 0) with (Zmod.of_Z (2 ^ 32) 0). ecancel_assumption.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - assumption.
      - assumption.
      - assumption.
      - assumption.
      - assumption. }
    intros (-> & -> & (kk & ->) & OS' & pad' & d & Hm' & Hlen).
    unfold stm in Hm'. cbn [sq scur sacc sdone spops] in Hm'. seprewrite_in wa4 Hm'.
    repeat straightline.
    split; [close_trace|].
    exists OS', pad', d.
    pose proof (match_ids_len (cross_of isb p) i O q) as Hle. 
    split.
    - repeat (match goal with y := _ |- _ => subst y end).
      rewrite (W_sub (Datatypes.length O) (Datatypes.length (mopp (match_ (cross_of isb p) i q O)))) in * by exact Hle.
      wa_goal. coqutil.Map.SeparationLogic.seprewrite (wa1 nop (W (Datatypes.length (mopp (match_ (cross_of isb p) i q O))))).
      assert (E : forall a b : word, (a - (a - b))%Zmod = b) by (intros; ring). rewrite E in *. ecancel_assumption.
    - exact Hlen.
  Qed.

  Global Instance spec_of_lim_rest : spec_of "lim_rest" :=
    fnspec! "lim_rest" same nsp ns tmp id price rest buy /
      (L : list ord) (g : ord) (x y : word) (isb : bool) (i p r : nat) R,
    { requires k tr m := m =* wa same ((flat_o (rev L) ++ enc_o g)%list) * wa nsp [W (List.length L)] * wa tmp [x; y] * R /\
        ns = W (List.length L) /\ id = W i /\ price = W p /\ rest = W r /\ buy = W (b2n isb) /\
        Z.of_nat (List.length L) < 2 ^ 32 /\ Z.of_nat p < 2 ^ 32 /\ Forall ord_ok L;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists x' y', M =* wa same (flat_o (rev (insert (Rof isb) (mkord i p r) L))) * wa nsp [W (S (List.length L))] *
                       wa tmp [x'; y'] * R }.

  Lemma lim_rest_ok : program_logic_goal_for_function! lim_rest.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      - ecancel_assumption.
      - reflexivity.
      - lazymatch goal with |- _ = W (oid ?o) => unify o (mkord i p r) end. reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - assumption.
      - assumption.
      - assumption. }
    intros (-> & -> & (kk & ->) & x' & y' & Hm').
    seprewrite_in wa1 Hm'.
    repeat straightline.
    split; [close_trace|].
    exists x', y'.
    repeat (match goal with yy := _ |- _ => subst yy end).
    rewrite <- W_S in *. coqutil.Map.SeparationLogic.seprewrite (wa1 nsp (W (S (Datatypes.length L)))). 
    ecancel_assumption.
  Qed.
End WithParameters.
