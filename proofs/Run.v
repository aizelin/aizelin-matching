(** Composition de [book_step] sur une suite d'événements : [book_run] (src/RunCode.v) réalise [Capacity.run_cap] : la suite bornée, côtés pleins compris. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array bedrock2.ZnWords.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Classes.RelationClasses Bool.
Import ListNotations.
From AizelinMatching Require Import Matching Capacity MatchingImpl InsertImpl CancelImpl MatchCode GlueCode RunCode MemOrd Tactics Loop MatchStep MatchRun InsertStep CancelStep HasId GlueSpec RunPure Glue.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).

Definition outp (out0 : word) (T : list trade) : word := Zmod.add out0 (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_t T)))).

Lemma firstn_S_snoc {A} j (l : list A) d : (j < Datatypes.length l)%nat -> firstn (S j) l = (firstn j l ++ [nth j l d])%list.
Proof.
  revert l. induction j as [|j IH]; intros [|x l] H; cbn in *; try lia; [reflexivity|]. f_equal. apply IH. lia.
Qed.

Lemma ev_addr (a : word) k : Zmod.add a (Zmod.mul (W k) (bits.of_Z 32 20)) = Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (5 * k))).
Proof. unfold W. rewrite Nat2Z.inj_mul. ZnWords. Qed.

Lemma outp_app out0 T ts : outp out0 (T ++ ts) = Zmod.add (outp out0 T) (Zmod.mul (W (Datatypes.length ts)) (bits.of_Z 32 16)).
Proof.
  unfold outp. rewrite slot_addr, addr_add, flat_t_app, length_app, !flat_t_length. f_equal. f_equal. lia.
Qed.

Lemma outp_app2 out0 T ts : Zmod.add (outp out0 T) (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_t ts)))) = outp out0 (T ++ ts).
Proof.
  unfold outp. rewrite addr_add, flat_t_app, length_app. f_equal. f_equal. lia.
Qed.

Section Mem5.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Local Notation "x + y" := (Zmod.add x y) : zmod_scope.
  Local Open Scope zmod_scope.
  Lemma wa5 (a w0 w1 w2 w3 w4 : word) :
    Lift1Prop.iff1 (wa a [w0; w1; w2; w3; w4])
      (sep (scalar32 a w0) (sep (scalar32 (a + bits.of_Z 32 4) w1) (sep (scalar32 (a + bits.of_Z 32 8) w2)
        (sep (scalar32 (a + bits.of_Z 32 12) w3) (scalar32 (a + bits.of_Z 32 16) w4))))).
  Proof.
    unfold wa. rewrite !array_cons, array_nil.
    rewrite !addr_add. cbn [Z.add].
    rewrite sep_emp_True_r. reflexivity.
  Qed.
End Mem5.

Section WithParameters.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

  Lemma evs_split (a A : word) j es d : (j < Datatypes.length es)%nat -> A = Zmod.add a (Zmod.mul (W j) (bits.of_Z 32 20)) ->
    Lift1Prop.iff1 (wa a (flat_evs es))
      (sep (wa a (flat_evs (firstn j es))) (sep (wa A (flat_ev (nth j es d))) (wa (Zmod.add A (bits.of_Z 32 20)) (flat_evs (skipn (S j) es))))).
  Proof.
    intros H HA. subst A.
    pose proof (evs_decomp es j d H) as E.
    assert (Hlen : Datatypes.length (flat_evs (firstn j es)) = (5 * j)%nat) by (rewrite flat_evs_length, length_firstn; lia).
    generalize (firstn j es) (nth j es d) (skipn (S j) es) E Hlen. intros l1 x l2 E' Hlen'.
    rewrite E'. rewrite flat_evs_app. change (flat_evs (x :: l2)) with (flat_ev x ++ flat_evs l2).
    rewrite wa_app, wa_app, Hlen'. rewrite ev_addr.
    change (4 * Z.of_nat (Datatypes.length (flat_ev x))) with 20. rewrite addr_add.
    reflexivity.
  Qed.

  Definition runst (bk ev out bids_p nbp asks_p nap tmp res : word) (pad : list (word * word * word * word)) (capn : nat)
    (R : mem -> Prop) (es : list event) (bj : book) (Tj : list trade) (m : mem) : Prop :=
    exists SB' SA' pad' y0 y1 y2 y3 z0 z1 z2 z3,
      (wa bk [bids_p; nbp; asks_p; nap; outp out Tj; tmp; res] ⋆
       (wa (Zmod.add bk (bits.of_Z 32 28)) [asks_p; nap; bids_p; nbp; outp out Tj; tmp; res] ⋆
       (wa bids_p (flat_o ((rev (bids bj) ++ SB')%list)) ⋆ (wa nbp [W (Datatypes.length (bids bj))] ⋆
       (wa asks_p (flat_o ((rev (asks bj) ++ SA')%list)) ⋆ (wa nap [W (Datatypes.length (asks bj))] ⋆
       (wa out (flat_t Tj) ⋆ (wa (outp out Tj) (flatw pad') ⋆ (wa tmp [y0; y1; y2; y3] ⋆
       (wa res [z0; z1; z2; z3] ⋆ (wa ev (flat_evs es) ⋆ R)))))))))))%sep m /\
      (Datatypes.length (bids bj) + Datatypes.length SB' = capn)%nat /\ (Datatypes.length (asks bj) + Datatypes.length SA' = capn)%nat /\
      (Datatypes.length Tj + Datatypes.length pad' = Datatypes.length pad)%nat.

  Global Instance spec_of_book_run : spec_of "book_run" :=
    fnspec! "book_run" bk ev n cap /
      (bids_p nbp asks_p nap out tmp res : word) (b : book) (SB SA : list ord) (pad : list (word * word * word * word))
      (x0 x1 x2 x3 r0 r1 r2 r3 : word) (es : list event) (capn : nat) R,
    { requires k tr m := m =* wa bk [bids_p; nbp; asks_p; nap; out; tmp; res] * wa (Zmod.add bk (bits.of_Z 32 28)) [asks_p; nap; bids_p; nbp; out; tmp; res] *
                           wa bids_p (flat_o ((rev (bids b) ++ SB)%list)) * wa nbp [W (Datatypes.length (bids b))] *
                           wa asks_p (flat_o ((rev (asks b) ++ SA)%list)) * wa nap [W (Datatypes.length (asks b))] *
                           wa out (flatw pad) * wa tmp [x0; x1; x2; x3] * wa res [r0; r1; r2; r3] * wa ev (flat_evs es) * R /\
        n = W (Datatypes.length es) /\ cap = W capn /\
        Inv b /\ Forall ord_ok (bids b) /\ Forall ord_ok (asks b) /\
        (Datatypes.length (bids b) + Datatypes.length SB = capn)%nat /\ (Datatypes.length (asks b) + Datatypes.length SA = capn)%nat /\
        Z.of_nat capn < 2 ^ 32 /\ Z.of_nat (Datatypes.length es) < 2 ^ 32 /\ Forall ev_ok es /\
        (Datatypes.length es * capn + capn < Datatypes.length pad)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        runst bk ev out bids_p nbp asks_p nap tmp res pad capn R es (fst (run_cap capn b es)) (snd (run_cap capn b es)) M }.

  Lemma book_run_ok : program_logic_goal_for_function! book_run.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    assert (HInv0 : Inv b) by assumption.
    assert (Hob0 : Forall ord_ok (bids b)) by assumption.
    assert (Hoa0 : Forall ord_ok (asks b)) by assumption.
    assert (Hl1 : (Datatypes.length (bids b) + Datatypes.length SB = capn)%nat) by assumption.
    assert (Hl2 : (Datatypes.length (asks b) + Datatypes.length SA = capn)%nat) by assumption.
    assert (Hcapb : Z.of_nat capn < 2 ^ 32) by assumption.
    assert (Hesb : Z.of_nat (Datatypes.length es) < 2 ^ 32) by assumption.
    assert (Hevs : Forall ev_ok es) by assumption.
    assert (Hpad : (Datatypes.length es * capn + capn < Datatypes.length pad)%nat) by assumption.
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (Datatypes.length es)
        (fun j m' => runst bk ev out bids_p nbp asks_p nap tmp res pad capn R es (fst (run_cap capn b (firstn j es))) (snd (run_cap capn b (firstn j es))) m' /\
                     (Datatypes.length (snd (run_cap capn b (firstn j es))) <= j * capn)%nat)
        Hesb ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinv1])].
    4: {
      cbn [firstn run_cap fst snd]. split; [|cbn; lia].
      exists SB, SA, pad, x0, x1, x2, x3, r0, r1, r2, r3. split; [|repeat split; try assumption; cbn; lia].
      unfold outp. cbn [flat_t flat_map Datatypes.length]. change (4 * Z.of_nat 0) with 0.
      replace (Zmod.add out (bits.of_Z 32 0)) with out by ZnWords.
      assert (Hnil : Lift1Prop.iff1 (wa out []) (emp True)) by (unfold wa; rewrite array_nil; reflexivity).
      coqutil.Map.SeparationLogic.seprewrite Hnil. coqutil.Map.SeparationLogic.seprewrite sep_emp_True_l. ecancel_assumption. }
    3: {
      intros j mA kA trA Hj (Hr & Htl).
      destruct Hr as (SB' & SA' & pad' & y0 & y1 & y2 & y3 & z0 & z1 & z2 & z3 & Hm0 & Hc1 & Hc2 & Hc3).
      set (bj := fst (run_cap capn b (firstn j es))) in *.
      set (Tj := snd (run_cap capn b (firstn j es))) in *.
      set (ee := nth j es (Cancel 0)) in *.
      assert (Hevj : Forall ev_ok (firstn j es)).
      { pose proof (firstn_skipn j es) as Hfs. pose proof Hevs as Hevs'. rewrite <- Hfs in Hevs'. apply Forall_app in Hevs'. tauto. }
      assert (Hee : ev_ok ee) by (apply (proj1 (Forall_forall _ _) Hevs); apply nth_In; exact Hj).
      destruct (run_cap_ord_ok capn (firstn j es) b Hob0 Hoa0 Hevj) as [Hobj Hoaj].
      pose proof (run_cap_inv capn (firstn j es) b HInv0) as HIj.
      pose proof (step_cap_nt_le capn bj ee) as Hnt.
      pose proof (Nat.mul_le_mono_r j (Datatypes.length es) capn (Nat.lt_le_incl _ _ Hj)) as Hmul.
      assert (HS : (S j * capn = j * capn + capn)%nat) by (cbn; lia).
      assert (Hbl : (Datatypes.length (bids bj) <= capn)%nat) by lia.
      assert (Hal : (Datatypes.length (asks bj) <= capn)%nat) by lia.
      assert (Hpb : (Datatypes.length (bids bj) < Datatypes.length pad')%nat) by lia.
      assert (Hpa : (Datatypes.length (asks bj) < Datatypes.length pad')%nat) by lia.
      assert (Hb32 : Z.of_nat (Datatypes.length (bids bj)) < 2 ^ 32) by lia.
      assert (Ha32 : Z.of_nat (Datatypes.length (asks bj)) < 2 ^ 32) by lia.
      destruct Hee as (Hid32 & Hpr32 & Hq32).
      set (A := Zmod.add ev (Zmod.mul (W j) (bits.of_Z 32 20))).
      seprewrite_in (evs_split ev A j es (Cancel 0) Hj eq_refl) Hm0.
      change (flat_ev (nth j es (Cancel 0))) with [W (ev_kind ee); W (b2n (ev_buy ee)); W (ev_id ee); W (ev_price ee); W (ev_qty ee)] in Hm0.
      seprewrite_in (wa5 A (W (ev_kind ee)) (W (b2n (ev_buy ee))) (W (ev_id ee)) (W (ev_price ee)) (W (ev_qty ee))) Hm0.
      change (Zmod.of_Z (2 ^ 32) (Z.of_nat j)) with (W j) in *.
      repeat straightline.
      straightline_call.
      { split; [ecancel_assumption|].
        pose proof HIj as HIj'. decompose record HIj'.
        repeat split; first [reflexivity | assumption | lia | (intros; reflexivity)]. }
      intros (-> & -> & (kk & ->) & SB2 & SA2 & pad2 & u0 & u1 & u2 & u3 & Hm1 & Hl3 & Hc4 & Hc5).
       seprewrite_in (wa7 bk bids_p nbp asks_p nap (outp out Tj) tmp res) Hm1. seprewrite_in (wa7 (Zmod.add bk (bits.of_Z 32 28)) asks_p nap bids_p nbp (outp out Tj) tmp res) Hm1.
       seprewrite_in (wa4 res (W (Datatypes.length (rtrades (step_cap capn bj ee)))) (W (rrested (step_cap capn bj ee))) (W (rdropped (step_cap capn bj ee))) (W (status_cap capn bj ee))) Hm1.
       seprewrite_in (wa4 tmp u0 u1 u2 u3) Hm1.
       seprewrite_in (wa_app (outp out Tj) (flat_t (rtrades (step_cap capn bj ee))) (flatw pad2)) Hm1.
       rewrite flat_t_length, <- slot_addr in Hm1.
       repeat straightline.
       split.
       { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
       split; [reflexivity|].
       split.
       { unfold l0, l'. rewrite map.put_put_same. f_equal. unfold t. exact (eq_sym (W_S j)). }
       rewrite (firstn_S_snoc j es (Cancel 0) Hj), run_cap_snoc. cbn [fst snd]. fold bj Tj ee.
       split.
       { exists SB2, SA2, pad2, u0, u1, u2, u3, (W (Datatypes.length (rtrades (step_cap capn bj ee)))), (W (rrested (step_cap capn bj ee))), (W (rdropped (step_cap capn bj ee))), (W (status_cap capn bj ee)).
         split; [|repeat split; try assumption; rewrite length_app; lia].
         rewrite outp_app. rewrite flat_t_app.
         coqutil.Map.SeparationLogic.seprewrite (wa_app out (flat_t Tj) (flat_t (rtrades (step_cap capn bj ee)))).
         coqutil.Map.SeparationLogic.seprewrite (evs_split ev A j es (Cancel 0) Hj eq_refl).
         change (flat_ev (nth j es (Cancel 0))) with [W (ev_kind ee); W (b2n (ev_buy ee)); W (ev_id ee); W (ev_price ee); W (ev_qty ee)].
         coqutil.Map.SeparationLogic.seprewrite (wa5 A (W (ev_kind ee)) (W (b2n (ev_buy ee))) (W (ev_id ee)) (W (ev_price ee)) (W (ev_qty ee))).
         wa_goal. unfold outp in *.
         repeat (match goal with yy := _ |- _ => subst yy end).
         ecancel_assumption. }
       { rewrite length_app. lia. } }
     2: {
       unfold l. repeat (rewrite map.get_put_diff by (intro; discriminate)). rewrite map.get_put_same. reflexivity. }
     1: {
       cbv [Morphisms.pointwise_relation Basics.impl].
       intros k1 t1 m1 l1 ((kx1 & ->) & -> & -> & Hfin).
       destruct Hfin as (Hr & _).
       rewrite firstn_all in Hr.
       repeat straightline.
       split.
       { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
       exact Hr. }
   Qed.
 End WithParameters.
