(** Faits purs pour la composition de [book_step] sur une suite d'événements : bornes, [ord_ok] conservé, découpage de [run]. *)
From Stdlib Require Import List Arith Lia Bool ZArith Zmod.Bits.
Import ListNotations.
From AizelinMatching Require Import Matching Capacity MatchingImpl GlueSpec MemOrd.

Local Open Scope list_scope.
Local Notation word := (bits 32).

Definition ev_ok (e : event) : Prop :=
  (Z.of_nat (ev_id e) < 2 ^ 32 /\ Z.of_nat (ev_price e) < 2 ^ 32 /\ Z.of_nat (ev_qty e) < 2 ^ 32)%Z.

Lemma match_mq_le cross tk : forall opp q, (mq (match_ cross tk q opp) <= q)%nat.
Proof.
  induction opp as [|m rest IH]; intros q; cbn; [lia|].
  destruct (Nat.eqb_spec q 0) as [->|Hq]; cbn; [lia|].
  destruct (cross (oprice m)); cbn; [|lia].
  destruct (Nat.ltb_spec q (oqty m)); cbn; [lia|].
  specialize (IH (q - oqty m)). lia.
Qed.

Lemma match_nt_le cross tk : forall opp q, (length (mts (match_ cross tk q opp)) <= length opp)%nat.
Proof.
  induction opp as [|m rest IH]; intros q; cbn; [lia|].
  destruct (Nat.eqb_spec q 0) as [->|Hq]; cbn; [lia|].
  destruct (cross (oprice m)); cbn; [|lia].
  destruct (Nat.ltb_spec q (oqty m)); cbn; [lia|].
  specialize (IH (q - oqty m)). lia.
Qed.

Lemma match_ord_ok cross tk : forall opp q, Forall ord_ok opp -> Forall ord_ok (mopp (match_ cross tk q opp)).
Proof.
  induction opp as [|m rest IH]; intros q H; cbn; [constructor|].
  inversion H as [|? ? Hm Hr]; subst.
  destruct (Nat.eqb_spec q 0) as [->|Hq]; cbn; [exact H|].
  destruct (cross (oprice m)); cbn; [|exact H].
  destruct (Nat.ltb_spec q (oqty m)); cbn.
  - constructor; [|exact Hr]. destruct Hm as (a & b & c). unfold ord_ok. cbn. repeat split; try assumption. lia.
  - apply IH; exact Hr.
Qed.

Lemma insert_ord_ok R o l : ord_ok o -> Forall ord_ok l -> Forall ord_ok (insert R o l).
Proof.
  intros Ho Hl. rewrite Forall_forall in *. intros x Hx. apply insert_in in Hx. destruct Hx as [<-|Hx]; [exact Ho|apply Hl; exact Hx].
Qed.

Lemma rm_ord_ok i l : Forall ord_ok l -> Forall ord_ok (rm i l).
Proof. intros H. rewrite Forall_forall in *. intros x Hx. apply H. eapply rm_sub; exact Hx. Qed.

Lemma step_ord_ok b e : Forall ord_ok (bids b) -> Forall ord_ok (asks b) -> ev_ok e ->
  Forall ord_ok (bids (rbook (step b e))) /\ Forall ord_ok (asks (rbook (step b e))).
Proof.
  intros Hb Ha He. destruct e as [[|] i p q|[|] i q|i]; cbv [ev_ok ev_id ev_price ev_qty] in He; destruct He as (H1 & H2 & H3); unfold step.
  - destruct (Nat.eqb q 0 || liveb b i)%bool; cbn [rbook bids asks]; [split; assumption|].
    split.
    + destruct (Nat.eqb (mq (match_ (fun a => Nat.leb a p) i q (asks b))) 0); [exact Hb|].
      apply insert_ord_ok; [|exact Hb]. pose proof (match_mq_le (fun a => Nat.leb a p) i (asks b) q). unfold ord_ok; cbn; lia.
    + apply match_ord_ok; exact Ha.
  - destruct (Nat.eqb q 0 || liveb b i)%bool; cbn [rbook bids asks]; [split; assumption|].
    split.
    + apply match_ord_ok; exact Hb.
    + destruct (Nat.eqb (mq (match_ (fun a => Nat.leb p a) i q (bids b))) 0); [exact Ha|].
      apply insert_ord_ok; [|exact Ha]. pose proof (match_mq_le (fun a => Nat.leb p a) i (bids b) q). unfold ord_ok; cbn; lia.
  - cbn [rbook bids asks]. split; [exact Hb|]. apply match_ord_ok; exact Ha.
  - cbn [rbook bids asks]. split; [|exact Ha]. apply match_ord_ok; exact Hb.
  - cbn [rbook bids asks]. split; apply rm_ord_ok; assumption.
Qed.

Lemma step_nt_le b e : (length (rtrades (step b e)) <= Nat.max (length (bids b)) (length (asks b)))%nat.
Proof.
  destruct e as [[|] i p q|[|] i q|i]; unfold step; cbn.
  - destruct (Nat.eqb q 0 || liveb b i)%bool; cbn; [lia|]. pose proof (match_nt_le (fun a => Nat.leb a p) i (asks b) q). lia.
  - destruct (Nat.eqb q 0 || liveb b i)%bool; cbn; [lia|]. pose proof (match_nt_le (fun a => Nat.leb p a) i (bids b) q). lia.
  - pose proof (match_nt_le (fun _ => true) i (asks b) q). lia.
  - pose proof (match_nt_le (fun _ => true) i (bids b) q). lia.
  - cbn. lia.
Qed.

Lemma step_cap_ord_ok C b e : Forall ord_ok (bids b) -> Forall ord_ok (asks b) -> ev_ok e ->
  Forall ord_ok (bids (rbook (step_cap C b e))) /\ Forall ord_ok (asks (rbook (step_cap C b e))).
Proof. intros Hb Ha He. unfold step_cap. destruct (full C b e); [split; assumption|apply step_ord_ok; assumption]. Qed.

Lemma step_cap_nt_le C b e : (length (rtrades (step_cap C b e)) <= Nat.max (length (bids b)) (length (asks b)))%nat.
Proof. unfold step_cap. destruct (full C b e); [cbn; lia|apply step_nt_le]. Qed.

Lemma run_cap_app C l1 : forall b l2, run_cap C b (l1 ++ l2) =
  (fst (run_cap C (fst (run_cap C b l1)) l2), snd (run_cap C b l1) ++ snd (run_cap C (fst (run_cap C b l1)) l2)).
Proof.
  induction l1 as [|x t IH]; intros b l2.
  - cbn. destruct (run_cap C b l2); reflexivity.
  - cbn [app run_cap]. rewrite (IH (rbook (step_cap C b x)) l2).
    destruct (run_cap C (rbook (step_cap C b x)) t) as [b1 t1]; cbn [fst snd]. destruct (run_cap C b1 l2) as [b2 t2]; cbn [fst snd].
    rewrite app_assoc. reflexivity.
Qed.

Lemma run_cap_snoc C es b e : run_cap C b (es ++ [e]) =
  (rbook (step_cap C (fst (run_cap C b es)) e), snd (run_cap C b es) ++ rtrades (step_cap C (fst (run_cap C b es)) e)).
Proof.
  rewrite run_cap_app. cbn [run_cap]. destruct (step_cap C (fst (run_cap C b es)) e) as [bk ts r d]; cbn. rewrite app_nil_r. reflexivity.
Qed.

Lemma run_cap_ord_ok C es : forall b, Forall ord_ok (bids b) -> Forall ord_ok (asks b) -> Forall ev_ok es ->
  Forall ord_ok (bids (fst (run_cap C b es))) /\ Forall ord_ok (asks (fst (run_cap C b es))).
Proof.
  induction es as [|e t IH]; intros b Hb Ha He; cbn [run_cap]; [split; assumption|].
  inversion He as [|? ? He1 Ht]; subst.
  destruct (step_cap_ord_ok C b e Hb Ha He1) as [H1 H2].
  pose proof (IH (rbook (step_cap C b e)) H1 H2 Ht) as H.
  destruct (run_cap C (rbook (step_cap C b e)) t) as [b' ts]. exact H.
Qed.

Lemma evs_decomp : forall (es : list event) j d, (j < length es)%nat -> es = firstn j es ++ nth j es d :: skipn (S j) es.
Proof.
  induction es as [|x t IH]; intros j d H; [cbn in H; lia|].
  destruct j as [|j]; [reflexivity|].
  cbn [firstn nth skipn app length] in *. f_equal. apply IH. lia.
Qed.

Definition flat_ev (e : event) : list word :=
  [W (ev_kind e); W (b2n (ev_buy e)); W (ev_id e); W (ev_price e); W (ev_qty e)].
Definition flat_evs (es : list event) : list word := flat_map flat_ev es.
Lemma flat_evs_app l1 l2 : flat_evs (l1 ++ l2) = flat_evs l1 ++ flat_evs l2.
Proof. apply flat_map_app. Qed.
Lemma flat_evs_length l : length (flat_evs l) = (5 * length l)%nat.
Proof. unfold flat_evs. induction l as [|o t IH]; cbn [flat_map length]; [reflexivity|]. rewrite length_app, IH. unfold flat_ev. cbn [length]. lia. Qed.
