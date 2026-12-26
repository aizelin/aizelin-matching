(** Recherche d'identifiant : [has_run] écrit dans [st] le résultat de [existsb (Nat.eqb i) (ids l)]. *)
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
From AizelinMatching Require Import Matching MatchCode MemOrd Tactics Loop.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).

(** Résultat après j éléments de A (ordre mémoire) : drapeau. *)
Definition hasf (i : nat) (A : list ord) : bool := existsb (fun o => Nat.eqb (oid o) i) A.

Section WithParameters.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

  Global Instance spec_of_has_step : spec_of "has_step" :=
    fnspec! "has_step" a st id t / (D r : list ord) (x : ord) (i : nat) (z : word) R,
    { requires k tr m := m =* wa a ((flat_o D ++ (enc_o x ++ flat_o r))%list) * wa st [z] * R /\
        id = W i /\ t = W (List.length D) /\ ord_ok x /\ Z.of_nat i < 2 ^ 32;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        M =* wa a ((flat_o D ++ (enc_o x ++ flat_o r))%list) *
             wa st [if Nat.eqb (oid x) i then bits.of_Z 32 1 else z] * R }.

  Lemma wa1 (a w : word) : Lift1Prop.iff1 (wa a [w]) (scalar32 a w).
  Proof. unfold wa. rewrite array_cons, array_nil. rewrite sep_emp_True_r. reflexivity. Qed.

  Lemma has_step_ok : program_logic_goal_for_function! has_step.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa1 Hm.
    seprewrite_in (wa_app a (flat_o D) (enc_o x ++ flat_o r)) Hm.
    seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o x) (flat_o r)) Hm.
    rewrite flat_o_length in Hm. rewrite <- (put_addr a (Datatypes.length D)) in Hm.
    change (enc_o x) with [W (oid x); W (oprice x); W (oqty x)] in Hm. seprewrite_in wa3 Hm.
    repeat straightline.
    match goal with Hq : ord_ok x |- _ => destruct Hq as (Hx1 & Hx2 & Hx3) end.
    hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
    - repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end).
      apply ub_iff in Hv. rewrite (W_eqb (oid x) i Hx1 ltac:(assumption)) in Hv. apply Nat.eqb_eq in Hv.
      repeat straightline. split; [close_trace|].
      rewrite (proj2 (Nat.eqb_eq _ _) Hv).
      cbn [andb]. 
      coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o D) (enc_o x ++ flat_o r)).
      coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o x) (flat_o r)).
      rewrite flat_o_length. rewrite <- (put_addr a (Datatypes.length D)).
      change (enc_o x) with [W (oid x); W (oprice x); W (oqty x)]. wa_goal.
      coqutil.Map.SeparationLogic.seprewrite (wa1 st (bits.of_Z 32 1)).
      repeat (match goal with y := _ |- _ => subst y end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
      ecancel_assumption.
    - repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end).
      apply ub_iff0 in Hv. rewrite (W_eqb (oid x) i Hx1 ltac:(assumption)) in Hv. apply Nat.eqb_neq in Hv.
      repeat straightline. split; [close_trace|].
      rewrite (proj2 (Nat.eqb_neq _ _) Hv).
      coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o D) (enc_o x ++ flat_o r)).
      coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o x) (flat_o r)).
      rewrite flat_o_length. rewrite <- (put_addr a (Datatypes.length D)).
      change (enc_o x) with [W (oid x); W (oprice x); W (oqty x)]. wa_goal.
      coqutil.Map.SeparationLogic.seprewrite (wa1 st z).
      repeat (match goal with y := _ |- _ => subst y end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
      ecancel_assumption.
  Qed.

  Lemma split_at (A : list ord) j : (j < List.length A)%nat ->
    A = (firstn j A ++ nth j A (mkord 0 0 0) :: skipn (S j) A)%list.
  Proof.
    intros H. destruct (nth_split A (mkord 0 0 0) H) as (l1 & l2 & E & Hl). remember (nth j A (mkord 0 0 0)) as x eqn:Hx. subst j. rewrite E. rewrite firstn_app, skipn_app, firstn_all, skipn_all2 by (cbn; lia). replace (S (Datatypes.length l1) - Datatypes.length l1)%nat with 1%nat by lia. replace (Datatypes.length l1 - Datatypes.length l1)%nat with 0%nat by lia. cbn. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma hasf_S (A : list ord) j i : (j < List.length A)%nat ->
    hasf i (firstn (S j) A) = (hasf i (firstn j A) || Nat.eqb (oid (nth j A (mkord 0 0 0))) i)%bool.
  Proof.
    intros H. pose proof (split_at A j H) as HA.
    set (D := firstn j A). set (x := nth j A (mkord 0 0 0)). set (r := skipn (S j) A).
    assert (HD : List.length D = j) by (unfold D; rewrite length_firstn; lia).
    assert (E : firstn (S j) A = (D ++ [x])%list).
    { rewrite HA at 1. replace (S j) with (List.length D + 1)%nat by lia. rewrite firstn_app_2. cbn. reflexivity. }
    rewrite E. unfold hasf. rewrite existsb_app. cbn. rewrite orb_false_r. reflexivity.
  Qed.

  Global Instance spec_of_has_run : spec_of "has_run" :=
    fnspec! "has_run" a n st id / (A : list ord) (i : nat) (z : word) R,
    { requires k tr m := m =* wa a (flat_o A) * wa st [z] * R /\
        n = W (List.length A) /\ id = W i /\ Z.of_nat (List.length A) < 2 ^ 32 /\ Z.of_nat i < 2 ^ 32 /\ Forall ord_ok A;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        M =* wa a (flat_o A) * wa st [W (b2n (hasf i A))] * R }.

  Lemma has_run_ok : program_logic_goal_for_function! has_run.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa1 Hm.
    repeat straightline.
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (Datatypes.length A)
        (fun j m' => (wa a (flat_o A) ⋆ (wa st [W (b2n (hasf i (firstn j A)))] ⋆ R))%sep m')
        ltac:(assumption) ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinv1])].
    4: { cbn [firstn hasf existsb b2n]. change (W 0) with (Zmod.of_Z (2 ^ 32) 0). 
         coqutil.Map.SeparationLogic.seprewrite (wa1 st (Zmod.of_Z (2 ^ 32) 0)).
         repeat (match goal with y := _ |- _ => subst y end). ecancel_assumption. }
    3: { intros j mA kA trA Hj Hm2.
         pose proof (split_at A j Hj) as HA.
         assert (HF : flat_o A = (flat_o (firstn j A) ++ (enc_o (nth j A (mkord 0 0 0)) ++ flat_o (skipn (S j) A)))%list).
         { rewrite HA at 1. unfold flat_o. rewrite flat_map_app. cbn [flat_map]. reflexivity. }
         assert (Hx : ord_ok (nth j A (mkord 0 0 0))).
         { rewrite Forall_forall in *. match goal with HF2 : forall x, In x A -> ord_ok x |- _ => apply HF2; apply nth_In; exact Hj end. }
         rewrite HF in Hm2.
         repeat straightline.
         straightline_call.
         { refine (conj _ (conj _ (conj _ (conj _ _)))).
           - ecancel_assumption.
           - reflexivity.
           - unfold W at 1. rewrite length_firstn, Nat.min_l by lia. reflexivity.
           - exact Hx.
           - assumption. }
         intros (-> & -> & (kk & ->) & Hm3).
         repeat straightline.
         split; [close_trace|].
         split; [reflexivity|].
         split.
         { repeat (match goal with y := map.put _ "t" _ |- _ => progress (unfold y) end). rewrite map.put_put_same. f_equal. unfold t. exact (eq_sym (W_S j)). }
         rewrite <- HF in Hm3. rewrite (hasf_S A j i Hj).
         destruct (Nat.eqb (oid (nth j A (mkord 0 0 0))) i) eqn:E; cbn [orb] in *.
         - rewrite orb_true_r. cbn [b2n]. change (W 1) with (Zmod.of_Z (2 ^ 32) 1). repeat (match goal with y := _ |- _ => subst y end). ecancel_assumption.
         - rewrite orb_false_r. repeat (match goal with y := _ |- _ => subst y end). ecancel_assumption. }
    2: { repeat (match goal with y := map.put _ _ _ |- _ => progress (unfold y) end). repeat (rewrite map.get_put_diff by (intro; discriminate)). rewrite map.get_put_same. reflexivity. }
    1: { cbv [Morphisms.pointwise_relation Basics.impl].
         intros k1 t1 mq1 lq1 ((kx1 & ->) & -> & -> & Hm2).
         rewrite firstn_all in Hm2.
         repeat straightline.
         split; [close_trace|].
         ecancel_assumption. }
  Qed.
End WithParameters.
