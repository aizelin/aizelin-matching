(* Ce qu'un carnet à limites garantit sur toute une suite d'événements, et non sur un seul pas :
   prix d'exécution, comptes de chaque ordre, priorité prix-temps, neutralité des identifiants.
   Chaque propriété est un prédicat sur un moteur quelconque [stp] : elle est prouvée de [step] et de [step_cap C],
   et réfutée par un moteur fautif en fin de fichier.  Aucun axiome. *)
From Stdlib Require Import List Arith Lia Bool Sorting.Sorted.
Import ListNotations.
From AizelinMatching Require Import Matching Capacity Priority.

(* ================= Vocabulaire ================= *)
Definition engine := book -> event -> result.

Fixpoint run_e (stp : engine) (b : book) (es : list event) : book * list trade :=
  match es with
  | [] => (b, [])
  | e :: t => let r := stp b e in
              let '(b', ts) := run_e stp (rbook r) t in (b', rtrades r ++ ts)
  end.
(* Carnet et échanges après la suite [es], depuis le carnet vide. *)
Definition book_after (stp : engine) (es : list event) : book := fst (run_e stp empty es).
Definition trades_of (stp : engine) (es : list event) : list trade := snd (run_e stp empty es).

Lemma run_e_step es : forall b, run_e step b es = run b es.
Proof. induction es as [|e t IH]; intros b; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma run_e_cap C es : forall b, run_e (step_cap C) b es = run_cap C b es.
Proof. induction es as [|e t IH]; intros b; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Definition other (s : side) : side := match s with Buy => Sell | Sell => Buy end.

(* L'événement [e] est un ordre de [i], du côté [s], qui accepte le prix [p]. *)
Definition accepts (e : event) (s : side) (i p : nat) : Prop :=
  match e with
  | Limit Buy j l _ => s = Buy /\ i = j /\ p <= l
  | Limit Sell j l _ => s = Sell /\ i = j /\ l <= p
  | Market s' j _ => s = s' /\ i = j
  | Cancel _ => False
  end.

Definition when (c : bool) (n : nat) : nat := if c then n else 0.
(* Quantité déposée sous l'identifiant [i], échangée (comme teneur ou preneur), encore au carnet, abandonnée ou annulée. *)
Fixpoint submitted (i : nat) (es : list event) : nat :=
  match es with [] => 0 | e :: t => when (Nat.eqb (taker_id e) i) (event_qty e) + submitted i t end.
Definition taken (i : nat) (ts : list trade) : nat := sumt (filter (fun t => Nat.eqb (tk t) i) ts).
Definition filled (i : nat) (ts : list trade) : nat := traded i ts + taken i ts.
Definition resting (i : nat) (b : book) : nat := rmq i (bids b) + rmq i (asks b).
Fixpoint lost_from (stp : engine) (i : nat) (b : book) (es : list event) : nat :=
  match es with
  | [] => 0
  | e :: t => when (Nat.eqb (taker_id e) i) (rdropped (stp b e)) + lost_from stp i (rbook (stp b e)) t
  end.
Definition lost (stp : engine) (i : nat) (es : list event) : nat := lost_from stp i empty es.

(* Chaque ordre déposé porte un identifiant neuf (les annulations ne déposent rien). *)
Definition order_ids (es : list event) : list nat := map taker_id (filter (fun e => negb (is_cancel e)) es).
Definition unique (es : list event) : Prop := NoDup (order_ids es).

Definition better (s : side) (p1 p2 : nat) : Prop := match s with Buy => p2 < p1 | Sell => p1 < p2 end.
Definition before (es : list event) (e1 e2 : event) : Prop := exists a b c, es = a ++ e1 :: b ++ e2 :: c.
(* L'ordre 1 passe avant l'ordre 2 : meilleur prix, ou même prix et déposé avant. *)
Definition has_priority (es : list event) (s : side) (i1 p1 q1 i2 p2 q2 : nat) : Prop :=
  In (Limit s i1 p1 q1) es /\ In (Limit s i2 p2 q2) es /\
  (better s p1 p2 \/ (p1 = p2 /\ before es (Limit s i1 p1 q1) (Limit s i2 p2 q2))).

(* ================= Propriétés d'un moteur ================= *)
(* Tout échange produit par l'événement [e] après la suite [pre] est à un prix que [e] accepte, et c'est le prix limite
   d'un ordre du teneur, déposé de l'autre côté avant [e]. *)
Definition fair_prices (stp : engine) : Prop := forall pre e t, In t (rtrades (stp (book_after stp pre) e)) ->
  exists s q, accepts e s (tk t) (tp t) /\ In (Limit (other s) (tm t) (tp t) q) pre.

(* Comptes exacts : ce qui est déposé sous un identifiant est échangé, encore au carnet, ou rendu. *)
Definition accounts (stp : engine) : Prop := forall es i,
  submitted i es = filled i (trades_of stp es) + resting i (book_after stp es) + lost stp i es.

(* Aucun ordre n'est exécuté au-delà de sa quantité, tous échanges de la suite cumulés. *)
Definition no_overfill (stp : engine) : Prop := forall es e, unique es -> In e es -> is_cancel e = false ->
  filled (taker_id e) (trades_of stp es) <= event_qty e.

(* Quand l'ordre au repos 2 est servi par [e], tout ordre prioritaire 1, ni refusé ni annulé, est entièrement exécuté. *)
Definition price_time (stp : engine) : Prop := forall pre e s i1 p1 q1 i2 p2 q2,
  unique (pre ++ [e]) -> has_priority pre s i1 p1 q1 i2 p2 q2 ->
  In i2 (map tm (rtrades (stp (book_after stp pre) e))) ->
  lost stp i1 (pre ++ [e]) = 0 ->
  filled i1 (trades_of stp (pre ++ [e])) = q1.

(* Renommer les identifiants renomme le résultat et ne change rien d'autre. *)
Definition ren_ord (f : nat -> nat) (o : ord) : ord := mkord (f (oid o)) (oprice o) (oqty o).
Definition ren_trade (f : nat -> nat) (t : trade) : trade := mktrade (f (tk t)) (f (tm t)) (tp t) (tq t).
Definition ren_book (f : nat -> nat) (b : book) : book := mkbook (map (ren_ord f) (bids b)) (map (ren_ord f) (asks b)).
Definition ren_event (f : nat -> nat) (e : event) : event :=
  match e with Limit s i p q => Limit s (f i) p q | Market s i q => Market s (f i) q | Cancel i => Cancel (f i) end.
Definition ren_result (f : nat -> nat) (r : result) : result :=
  mkresult (ren_book f (rbook r)) (map (ren_trade f) (rtrades r)) (rrested r) (rdropped r).
Definition injective (f : nat -> nat) : Prop := forall a b, f a = f b -> a = b.
Definition id_neutral (stp : engine) : Prop := forall f es, injective f ->
  book_after stp (map (ren_event f) es) = ren_book f (book_after stp es) /\
  trades_of stp (map (ren_event f) es) = map (ren_trade f) (trades_of stp es).

(* Moteurs visés : chaque pas est celui de [step], ou le refus sans effet d'un ordre. *)
Definition step_or_refuse (stp : engine) : Prop := forall b e,
  stp b e = step b e \/ (is_cancel e = false /\ stp b e = mkresult b [] 0 (event_qty e)).
Lemma step_sor : step_or_refuse step.
Proof. intros b e. left. reflexivity. Qed.
Lemma step_cap_sor C : step_or_refuse (step_cap C).
Proof.
  intros b e. unfold step_cap. destruct (full C b e) eqn:F; [right|left; reflexivity].
  split; [|reflexivity]. destruct e; [reflexivity|reflexivity|discriminate F].
Qed.

(* ================= Suites ================= *)
Lemma run_e_snoc stp e : forall es b,
  run_e stp b (es ++ [e]) = (rbook (stp (fst (run_e stp b es)) e), snd (run_e stp b es) ++ rtrades (stp (fst (run_e stp b es)) e)).
Proof.
  induction es as [|a t IH]; intros b; cbn; [rewrite app_nil_r; reflexivity|].
  rewrite IH. destruct (run_e stp (rbook (stp b a)) t) as [b' ts]. cbn. rewrite app_assoc. reflexivity.
Qed.
Lemma book_snoc stp es e : book_after stp (es ++ [e]) = rbook (stp (book_after stp es) e).
Proof. unfold book_after. rewrite run_e_snoc. reflexivity. Qed.
Lemma trades_snoc stp es e : trades_of stp (es ++ [e]) = trades_of stp es ++ rtrades (stp (book_after stp es) e).
Proof. unfold trades_of, book_after. rewrite run_e_snoc. reflexivity. Qed.
Lemma lost_snoc stp i e : forall es b,
  lost_from stp i b (es ++ [e]) = lost_from stp i b es + when (Nat.eqb (taker_id e) i) (rdropped (stp (fst (run_e stp b es)) e)).
Proof.
  induction es as [|a t IH]; intros b; cbn; [lia|]. rewrite IH.
  destruct (run_e stp (rbook (stp b a)) t) as [b' ts]. cbn. lia.
Qed.
Lemma submitted_snoc i e es : submitted i (es ++ [e]) = submitted i es + when (Nat.eqb (taker_id e) i) (event_qty e).
Proof. induction es as [|a t IH]; cbn; lia. Qed.

Lemma sumt_app l1 l2 : sumt (l1 ++ l2) = sumt l1 + sumt l2.
Proof. induction l1; cbn; lia. Qed.
Lemma filled_app i l1 l2 : filled i (l1 ++ l2) = filled i l1 + filled i l2.
Proof. unfold filled, traded, taken. rewrite !filter_app, !sumt_app. lia. Qed.

Lemma sor_inv stp b e : step_or_refuse stp -> Inv b -> Inv (rbook (stp b e)).
Proof. intros H HI. destruct (H b e) as [->|[_ ->]]; [apply step_inv|]; exact HI. Qed.
Lemma book_after_inv stp es : step_or_refuse stp -> Inv (book_after stp es).
Proof.
  intros H. induction es as [|e es IH] using rev_ind; [exact inv_empty|]. rewrite book_snoc. apply sor_inv; assumption.
Qed.

(* ================= Comptes ================= *)
Lemma taken_all i j ts : Forall (fun t => j = tk t) ts -> taken i ts = when (Nat.eqb j i) (sumt ts).
Proof.
  unfold taken, when. induction 1 as [|t ts E _ IH]; cbn; [destruct (Nat.eqb j i); reflexivity|].
  rewrite <- E. destruct (Nat.eqb j i); cbn; lia.
Qed.
Lemma rmq_insert R o i : forall l, ~ In (oid o) (ids l) ->
  rmq i (insert R o l) = rmq i l + when (Nat.eqb (oid o) i) (oqty o).
Proof.
  unfold when. induction l as [|h t IH]; cbn; intros Hn; [destruct (Nat.eqb (oid o) i); lia|].
  assert (oid h <> oid o /\ ~ In (oid o) (ids t)) as [Hh Ht] by (split; intros K; apply Hn; auto).
  destruct (R (oprice h) (oprice o)); cbn.
  - destruct (Nat.eqb_spec (oid h) i); [|apply IH; exact Ht]. destruct (Nat.eqb_spec (oid o) i); [congruence|lia].
  - destruct (Nat.eqb_spec (oid o) i); [|lia]. subst i.
    destruct (Nat.eqb_spec (oid h) (oid o)); [congruence|]. rewrite rmq_notin by exact Ht. lia.
Qed.
Lemma rmq_rm i j : forall l, NoDup (ids l) -> rmq i l = rmq i (rm j l) + when (Nat.eqb j i) (rmq j l).
Proof.
  unfold when. induction l as [|h t IH]; cbn; intros Hn; [destruct (Nat.eqb j i); reflexivity|].
  inversion Hn as [|? ? Hh Ht]; subst. specialize (IH Ht).
  destruct (Nat.eqb_spec (oid h) j) as [E|E]; cbn.
  - subst j. destruct (Nat.eqb_spec (oid h) i) as [F|F]; [|lia]. subst i. rewrite rmq_notin by exact Hh. lia.
  - destruct (Nat.eqb_spec (oid h) i) as [F|F]; [|exact IH]. destruct (Nat.eqb_spec j i); [congruence|lia].
Qed.

Lemma match_accounts cross j q i opp : NoDup (ids opp) ->
  rmq i opp + when (Nat.eqb j i) q =
  rmq i (mopp (match_ cross j q opp)) + filled i (mts (match_ cross j q opp)) + when (Nat.eqb j i) (mq (match_ cross j q opp)).
Proof.
  intros Hn. pose proof (match_per_order cross j i opp q Hn) as H1. destruct (match_conserve cross j opp q) as [H2 _].
  unfold filled. rewrite (taken_all i j) by apply match_taker. unfold when. destruct (Nat.eqb j i); lia.
Qed.

Lemma step_accounts b e i : Inv b ->
  resting i b + when (Nat.eqb (taker_id e) i) (event_qty e) =
  resting i (rbook (step b e)) + filled i (rtrades (step b e)) + when (Nat.eqb (taker_id e) i) (rdropped (step b e)).
Proof.
  intros HI. pose proof (inv_nb _ HI) as Nb. pose proof (inv_na _ HI) as Na. unfold resting.
  assert (F0 : filled i [] = 0) by reflexivity.
  destruct e as [[|] j p q|[|] j q|j]; cbn [taker_id event_qty]; unfold step.
  - destruct (Nat.eqb q 0 || liveb b j)%bool eqn:G; cbn [rbook rtrades rdropped bids asks]; [lia|].
    apply orb_false_iff in G as [_ G]. apply liveb_false in G as [Gb _].
    pose proof (match_accounts (fun a => Nat.leb a p) j q i (asks b) Na) as H.
    destruct (Nat.eqb_spec (mq (match_ (fun a => Nat.leb a p) j q (asks b))) 0) as [E|E];
      [rewrite E in H|rewrite rmq_insert by exact Gb; cbn [oid oqty]];
      unfold when in *; destruct (Nat.eqb j i); lia.
  - destruct (Nat.eqb q 0 || liveb b j)%bool eqn:G; cbn [rbook rtrades rdropped bids asks]; [lia|].
    apply orb_false_iff in G as [_ G]. apply liveb_false in G as [_ Ga].
    pose proof (match_accounts (fun a => Nat.leb p a) j q i (bids b) Nb) as H.
    destruct (Nat.eqb_spec (mq (match_ (fun a => Nat.leb p a) j q (bids b))) 0) as [E|E];
      [rewrite E in H|rewrite rmq_insert by exact Ga; cbn [oid oqty]];
      unfold when in *; destruct (Nat.eqb j i); lia.
  - pose proof (match_accounts (fun _ => true) j q i (asks b) Na) as H. cbn [rbook rtrades rdropped bids asks]. lia.
  - pose proof (match_accounts (fun _ => true) j q i (bids b) Nb) as H. cbn [rbook rtrades rdropped bids asks]. lia.
  - cbn [rbook rtrades rdropped bids asks]. pose proof (rmq_rm i j _ Nb). pose proof (rmq_rm i j _ Na).
    unfold when in *. destruct (Nat.eqb j i); lia.
Qed.

Theorem sor_accounts stp : step_or_refuse stp -> accounts stp.
Proof.
  intros H es i. induction es as [|e es IH] using rev_ind; [reflexivity|].
  unfold lost in *. rewrite submitted_snoc, trades_snoc, book_snoc, filled_app, lost_snoc. fold (book_after stp es).
  pose proof (step_accounts (book_after stp es) e i (book_after_inv stp es H)) as S.
  destruct (H (book_after stp es) e) as [E|[_ E]]; rewrite E; [lia|].
  cbn [rbook rtrades rdropped]. change (filled i []) with 0. lia.
Qed.

(* ================= Identifiants neufs ================= *)
Lemma order_ids_app a b : order_ids (a ++ b) = order_ids a ++ order_ids b.
Proof. unfold order_ids. rewrite filter_app, map_app. reflexivity. Qed.
Lemma order_ids_cons e es : is_cancel e = false -> order_ids (e :: es) = taker_id e :: order_ids es.
Proof. intros H. unfold order_ids. cbn. rewrite H. reflexivity. Qed.
Lemma in_order_ids e es : In e es -> is_cancel e = false -> In (taker_id e) (order_ids es).
Proof. intros H C. unfold order_ids. apply in_map, filter_In. rewrite C. auto. Qed.
Lemma unique_app a b : unique (a ++ b) -> unique a.
Proof. unfold unique. rewrite order_ids_app. apply NoDup_app_remove_r. Qed.
Lemma unique_snoc es e : unique (es ++ [e]) -> is_cancel e = false -> ~ In (taker_id e) (order_ids es).
Proof.
  unfold unique. rewrite order_ids_app. intros H C. rewrite (order_ids_cons e [] C) in H.
  apply NoDup_remove_2 in H. rewrite app_nil_r in H. exact H.
Qed.

Lemma unique_eq es e e' : unique es -> In e es -> In e' es -> is_cancel e = false -> is_cancel e' = false ->
  taker_id e = taker_id e' -> e = e'.
Proof.
  unfold unique. induction es as [|a t IH]; [intros _ []|]. intros U H H' C C' E.
  assert (U' : NoDup (order_ids t)).
  { unfold order_ids in *. cbn in U. destruct (negb (is_cancel a)); [inversion U; assumption|exact U]. }
  destruct H as [->|H], H' as [->|H']; try reflexivity; [| |exact (IH U' H H' C C' E)]; exfalso.
  - rewrite order_ids_cons in U by exact C. inversion U as [|? ? N _]; subst. apply N. rewrite E. apply in_order_ids; assumption.
  - rewrite order_ids_cons in U by exact C'. inversion U as [|? ? N _]; subst. apply N. rewrite <- E. apply in_order_ids; assumption.
Qed.

Lemma submitted_none i es : ~ In i (order_ids es) -> submitted i es = 0.
Proof.
  induction es as [|a t IH]; [reflexivity|]. intros N. unfold order_ids in *.
  destruct a as [s j p q|s j q|j]; cbn in *; unfold when;
    (destruct (Nat.eqb_spec j i) as [E|E]; [|apply IH; tauto]); [tauto|tauto|apply IH; tauto].
Qed.
Lemma submitted_one es e : unique es -> In e es -> is_cancel e = false -> submitted (taker_id e) es = event_qty e.
Proof.
  intros U H C. apply in_split in H as (a & b & ->). unfold unique in U.
  rewrite order_ids_app, order_ids_cons in U by exact C. pose proof (NoDup_remove_2 _ _ _ U) as N.
  assert (App : forall x y, submitted (taker_id e) (x ++ y) = submitted (taker_id e) x + submitted (taker_id e) y)
    by (induction x as [|z x IHx]; intros y; cbn; [reflexivity|]; rewrite IHx; lia).
  rewrite App. cbn. unfold when. rewrite Nat.eqb_refl.
  rewrite !submitted_none by (intros K; apply N, in_or_app; auto). lia.
Qed.

Theorem sor_no_overfill stp : step_or_refuse stp -> no_overfill stp.
Proof.
  intros H es e U He C. pose proof (sor_accounts stp H es (taker_id e)) as A. rewrite (submitted_one es e U He C) in A. lia.
Qed.

(* ================= Le carnet et la suite qui l'a produit ================= *)
Definition ahead (es : list event) (s : side) (x y : ord) : Prop :=
  better s (oprice x) (oprice y) \/
  (oprice x = oprice y /\ exists q1 q2, before es (Limit s (oid x) (oprice x) q1) (Limit s (oid y) (oprice y) q2)).
(* Tout ordre au repos a été déposé, de ce côté et à ce prix ; chaque file suit le prix puis l'ordre des dépôts. *)
Definition traced (es : list event) (b : book) : Prop := forall s,
  (forall x, In x (own_side s b) -> exists q, In (Limit s (oid x) (oprice x) q) es) /\
  StronglySorted (ahead es s) (own_side s b).

Lemma ahead_mono es e s x y : ahead es s x y -> ahead (es ++ [e]) s x y.
Proof.
  intros [H|[H (q1 & q2 & a & b & c & E)]]; [left; exact H|right]. split; [exact H|].
  exists q1, q2, a, b, (c ++ [e]). rewrite E, <- app_assoc. cbn. rewrite <- app_assoc. reflexivity.
Qed.
Lemma traced_mono es e b : traced es b -> traced (es ++ [e]) b.
Proof.
  intros H s. destruct (H s) as [H1 H2]. split.
  - intros x Hx. destruct (H1 x Hx) as [q Hq]. exists q. apply in_or_app. auto.
  - eapply ss_impl; [|exact H2]. intros. apply ahead_mono. assumption.
Qed.

Lemma ss_skipn {A} (P : A -> A -> Prop) k : forall l, StronglySorted P l -> StronglySorted P (skipn k l).
Proof. induction k as [|k IH]; intros [|x l] H; cbn; auto. apply IH. inversion H; assumption. Qed.
Lemma ss_rm P i : forall l, StronglySorted P l -> StronglySorted P (rm i l).
Proof.
  induction l as [|h t IH]; cbn; intros H; [constructor|]. inversion H as [|? ? Ht Hh]; subst.
  destruct (Nat.eqb (oid h) i); [exact Ht|]. constructor; [apply IH; exact Ht|].
  rewrite Forall_forall in *. intros x Hx. apply Hh. eapply rm_sub; exact Hx.
Qed.
Lemma ss_mid {A} (P : A -> A -> Prop) o l2 : forall l1, StronglySorted P (l1 ++ l2) ->
  Forall (fun h => P h o) l1 -> Forall (P o) l2 -> StronglySorted P (l1 ++ o :: l2).
Proof.
  induction l1 as [|h t IH]; cbn; intros H H1 H2; [constructor; assumption|].
  inversion H as [|? ? Ht Hh]; subst. inversion H1 as [|? ? Ho H1']; subst. constructor; [apply IH; assumption|].
  apply Forall_app in Hh as [Ha Hb]. apply Forall_app. split; [exact Ha|constructor; assumption].
Qed.

(* Un pas fait à chaque côté l'une de ces trois choses. *)
Lemma step_side b e s :
  queue_kept (own_side s b) (own_side s (rbook (step b e))) \/
  (exists i p q q', e = Limit s i p q /\ own_side s (rbook (step b e)) = insert (own_rank s) (mkord i p q') (own_side s b)) \/
  (exists i, own_side s (rbook (step b e)) = rm i (own_side s b)).
Proof.
  assert (Refl : forall l, queue_kept l l) by (intros l; exists 0; left; reflexivity).
  destruct e as [s' i p q|s' i q|i]; [| |right; right; exists i; destruct s; reflexivity].
  - destruct s', s; unfold step; destruct (Nat.eqb q 0 || liveb b i)%bool; cbn [rbook own_side bids asks];
      try (left; apply Refl); try (left; apply match_queue_kept);
      match goal with |- context [if Nat.eqb ?x 0 then _ else _] => destruct (Nat.eqb x 0) end;
      try (left; apply Refl); right; left; do 4 eexists; split; reflexivity.
  - left. destruct s', s; cbn [step rbook own_side bids asks]; first [apply Refl|apply match_queue_kept].
Qed.

Lemma traced_insert es s i p q q' l : sorted (own_rank s) l ->
  (forall x, In x l -> exists q0, In (Limit s (oid x) (oprice x) q0) es) ->
  StronglySorted (ahead (es ++ [Limit s i p q]) s) l ->
  StronglySorted (ahead (es ++ [Limit s i p q]) s) (insert (own_rank s) (mkord i p q') l).
Proof.
  intros Hs Ho Ha.
  assert (Late : forall x, In x l -> oprice x = p -> ahead (es ++ [Limit s i p q]) s x (mkord i p q')).
  { intros x Hx E. right. split; [exact E|]. destruct (Ho x Hx) as [q0 H]. apply in_split in H as (a & c & ->).
    exists q0, q, a, c, []. rewrite <- app_assoc. reflexivity. }
  destruct s; cbn [own_rank] in *;
    [destruct (rest_time_priority_buy (mkord i p q') l Hs) as (l1 & l2 & E & -> & H1 & H2)
    |destruct (rest_time_priority_sell (mkord i p q') l Hs) as (l1 & l2 & E & -> & H1 & H2)];
    subst l; (apply ss_mid; [exact Ha| |]); rewrite Forall_forall in *; intros x Hx.
  - specialize (H1 x Hx). cbn in H1. destruct (Nat.eq_dec (oprice x) p) as [F|F]; [apply Late; [apply in_or_app; auto|exact F]|].
    left. cbn. lia.
  - left. exact (H2 x Hx).
  - specialize (H1 x Hx). cbn in H1. destruct (Nat.eq_dec (oprice x) p) as [F|F]; [apply Late; [apply in_or_app; auto|exact F]|].
    left. cbn. lia.
  - left. exact (H2 x Hx).
Qed.

Lemma traced_step es b e : Inv b -> traced es b -> traced (es ++ [e]) (rbook (step b e)).
Proof.
  intros HI H0. pose proof (traced_mono es e b H0) as H. intros s. destruct (H s) as [H1 H2].
  destruct (step_side b e s) as [[k [K|(m & rest & q & K & _ & K')]]|[(i & p & q & q' & Ee & K)|[i K]]].
  - rewrite K. split; [intros x Hx; apply H1; eapply skipn_in; exact Hx|apply ss_skipn; exact H2].
  - rewrite K'. pose proof (ss_skipn _ k _ H2) as S. rewrite K in S. split.
    + intros x [<-|Hx]; cbn [oid oprice]; apply H1; apply (skipn_in _ k); rewrite K; [left; reflexivity|right; exact Hx].
    + inversion S as [|? ? S1 S2]; subst. constructor; [exact S1|exact S2].
  - rewrite K. subst e. split.
    + intros x Hx. apply insert_in in Hx as [<-|Hx]; [|exact (H1 x Hx)].
      exists q. apply in_or_app. right. left. reflexivity.
    + apply traced_insert; [destruct s; apply HI|exact (proj1 (H0 s))|exact H2].
  - rewrite K. split; [intros x Hx; apply H1; eapply rm_sub; exact Hx|apply ss_rm; exact H2].
Qed.

Lemma book_traced stp es : step_or_refuse stp -> traced es (book_after stp es).
Proof.
  intros H. induction es as [|e es IH] using rev_ind.
  - intros s. destruct s; (split; [intros x []|constructor]).
  - rewrite book_snoc. destruct (H (book_after stp es) e) as [->|[_ ->]]; [|apply traced_mono; exact IH].
    apply traced_step; [apply book_after_inv; exact H|exact IH].
Qed.

(* ================= Prix ================= *)
Lemma maker_side_own e : is_cancel e = false -> exists s,
  (forall b, maker_side b e = own_side (other s) b) /\
  (forall b t, Inv b -> In t (rtrades (step b e)) -> accepts e s (tk t) (tp t)).
Proof.
  intros C.
  assert (K : forall b t, In t (rtrades (step b e)) -> tk t = taker_id e)
    by (intros b t Ht; exact (proj1 (proj1 (Forall_forall _ _) (step_trade_maker_price b e) t Ht))).
  assert (L : forall b t, Inv b -> In t (rtrades (step b e)) ->
     match e with Limit Buy _ p _ => tp t <= p | Limit Sell _ p _ => p <= tp t | _ => True end).
  { intros b t HI Ht. pose proof (step_price_priority b e HI) as P. destruct e as [[|] i p q|s i q|i]; auto;
      destruct P as [_ P]; exact (proj1 (Forall_forall _ _) P t Ht). }
  destruct e as [[|] i p q|[|] i q|i]; [exists Buy|exists Sell|exists Buy|exists Sell|discriminate C];
    (split; [reflexivity|]); intros b t HI Ht; specialize (K b t Ht); specialize (L b t HI Ht);
    cbn [accepts taker_id] in *; auto.
Qed.

Theorem sor_fair_prices stp : step_or_refuse stp -> fair_prices stp.
Proof.
  intros H pre e t Ht. destruct (H (book_after stp pre) e) as [E|[_ E]]; rewrite E in Ht; [|destruct Ht].
  destruct (is_cancel e) eqn:C; [destruct e; try discriminate C; destruct Ht|].
  destruct (maker_side_own e C) as (s & Hs & A).
  destruct (proj1 (Forall_forall _ _) (step_trade_maker_price (book_after stp pre) e) t Ht) as (_ & m & Hm & Ei & Ep).
  rewrite Hs in Hm. destruct (proj1 (book_traced stp pre H (other s)) m Hm) as [q Hq].
  exists s, q. split; [exact (A _ t (book_after_inv stp pre H) Ht)|]. rewrite Ei, Ep. exact Hq.
Qed.

(* ================= Priorité prix-temps sur la suite ================= *)
Lemma nodup_order {A} (x y : A) : forall l a b c a' b' c', NoDup l ->
  l = a ++ x :: b ++ y :: c -> l = a' ++ y :: b' ++ x :: c' -> False.
Proof.
  induction l as [|h l IH]; intros a b c a' b' c' N E E'; [destruct a; discriminate E|].
  inversion N as [|? ? Nh Nl]; subst.
  destruct a as [|z a], a' as [|z' a']; cbn in E, E'; injection E as Eh E; injection E' as Eh' E'.
  - apply Nh. rewrite E, Eh'. apply in_or_app. right. left. reflexivity.
  - apply Nh. rewrite E', Eh. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity.
  - apply Nh. rewrite E, Eh'. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity.
  - exact (IH _ _ _ _ _ _ Nl E E').
Qed.
Lemma before_ids es e1 e2 : before es e1 e2 -> is_cancel e1 = false -> is_cancel e2 = false ->
  exists a b c, order_ids es = a ++ taker_id e1 :: b ++ taker_id e2 :: c.
Proof.
  intros (a & b & c & ->) C1 C2. exists (order_ids a), (order_ids b), (order_ids c).
  rewrite order_ids_app, order_ids_cons, order_ids_app, order_ids_cons by assumption. reflexivity.
Qed.
Lemma before_asym es e1 e2 : unique es -> before es e1 e2 -> before es e2 e1 ->
  is_cancel e1 = false -> is_cancel e2 = false -> False.
Proof.
  intros U B B' C1 C2. destruct (before_ids _ _ _ B C1 C2) as (a & b & c & E).
  destruct (before_ids _ _ _ B' C2 C1) as (a' & b' & c' & E'). exact (nodup_order _ _ _ _ _ _ _ _ _ U E E').
Qed.
Lemma better_irrefl s p : ~ better s p p.
Proof. destruct s; cbn; lia. Qed.
Lemma better_asym s p p' : better s p p' -> ~ better s p' p.
Proof. destruct s; cbn; lia. Qed.

Lemma ss_split {A} (P : A -> A -> Prop) m l2 : forall l1, StronglySorted P (l1 ++ m :: l2) -> Forall (P m) l2.
Proof. induction l1 as [|h t IH]; cbn; intros H; inversion H; subst; auto. Qed.

Lemma limit_inj es s i p q s' p' q' : unique es -> In (Limit s i p q) es -> In (Limit s' i p' q') es ->
  s = s' /\ p = p' /\ q = q'.
Proof.
  intros U H H'. assert (E : Limit s i p q = Limit s' i p' q') by (eapply unique_eq; eauto).
  injection E as -> -> ->. auto.
Qed.

(* Dans un carnet tracé, un ordre prioritaire n'est jamais derrière. *)
Lemma priority_not_behind es s i1 p1 q1 i2 p2 q2 m x : unique es -> has_priority es s i1 p1 q1 i2 p2 q2 ->
  oid m = i2 -> oprice m = p2 -> oid x = i1 -> oprice x = p1 -> ~ ahead es s m x.
Proof.
  intros U (L1 & L2 & Pr) E1 E2 E3 E4 A. unfold ahead in A. rewrite E1, E2, E3, E4 in A.
  destruct A as [A|[A (qa & qb & B)]], Pr as [Pr|[Pr B']].
  - exact (better_asym _ _ _ A Pr).
  - rewrite Pr in A. exact (better_irrefl _ _ A).
  - rewrite A in Pr. exact (better_irrefl _ _ Pr).
  - assert (I2 : In (Limit s i2 p2 qa) es /\ In (Limit s i1 p1 qb) es).
    { destruct B as (a & c & d & ->).
      split; apply in_or_app; right; [left; reflexivity|right; apply in_or_app; right; left; reflexivity]. }
    destruct I2 as [I2 I1].
    destruct (limit_inj _ _ _ _ _ _ _ _ U L2 I2) as (_ & _ & <-).
    destruct (limit_inj _ _ _ _ _ _ _ _ U L1 I1) as (_ & _ & <-).
    exact (before_asym _ _ _ U B B' eq_refl eq_refl).
Qed.

Theorem sor_price_time stp : step_or_refuse stp -> price_time stp.
Proof.
  intros H pre e s i1 p1 q1 i2 p2 q2 U Pr Ht Hl. pose proof Pr as (L1 & L2 & Pr').
  pose proof (unique_app _ _ U) as Up. pose proof (book_after_inv stp pre H) as HI.
  pose proof (book_traced stp pre H) as Tr.
  assert (L1' : In (Limit s i1 p1 q1) (pre ++ [e])) by (apply in_or_app; auto).
  assert (Gone : ~ In i1 (ids (own_side s (rbook (stp (book_after stp pre) e))))).
  { set (b := book_after stp pre) in *.
    destruct (H b e) as [E|[_ E]]; rewrite E in Ht |- *; [|destruct Ht]. clear E.
    destruct (is_cancel e) eqn:C; [destruct e; try discriminate C; destruct Ht|].
    destruct (maker_side_own e C) as (s0 & Hs & _).
    pose proof Ht as Ht'. apply in_map_iff in Ht' as (t & Et & Hin).
    destruct (proj1 (Forall_forall _ _) (step_trade_maker_price b e) t Hin) as (_ & m & Hm & Em & _).
    rewrite Et in Em. rewrite Hs in Hm. destruct (proj1 (Tr (other s0)) m Hm) as [q Hq]. rewrite <- Em in Hq.
    destruct (limit_inj _ _ _ _ _ _ _ _ Up L2 Hq) as (Es & Ep & _). rewrite <- Es in Hs, Hm. clear Hq q.
    rewrite <- Hs. intros K.
    assert (K0 : In i1 (ids (maker_side b e))).
    { destruct (step_maker_cases b e) as [[_ F]|(cross & q & _ & F)]; rewrite F in K; [exact K|].
      eapply match_left_sub; exact K. }
    rewrite Hs in K0. apply in_map_iff in K0 as (x & Ex & Hx).
    destruct (proj1 (Tr s) x Hx) as [q Hq]. rewrite Ex in Hq.
    destruct (limit_inj _ _ _ _ _ _ _ _ Up L1 Hq) as (_ & Epx & _). clear Hq q.
    pose proof (proj2 (Tr s)) as So. apply in_split in Hx as (l1 & l2 & El). rewrite El in So, Hm.
    apply in_app_or in Hm as [Hm|[Hm|Hm]].
    - (* m devant x : contraire à la priorité *)
      apply in_split in Hm as (l3 & l4 & ->). rewrite <- app_assoc in So. cbn in So.
      apply ss_split in So. rewrite Forall_forall in So.
      apply (priority_not_behind _ _ _ _ _ _ _ _ m x Up Pr); auto. apply So, in_or_app. right. left. reflexivity.
    - (* m = x *)
      subst m. assert (E12 : i1 = i2) by congruence. rewrite <- E12 in L2, Pr'.
      destruct (limit_inj _ _ _ _ _ _ _ _ Up L1 L2) as (_ & Q1 & Q2). rewrite <- Q1, <- Q2 in Pr'.
      destruct Pr' as [Q|[_ B]]; [exact (better_irrefl _ _ Q)|exact (before_asym _ _ _ Up B B eq_refl eq_refl)].
    - (* x devant m : m n'est servi que si x est parti *)
      rewrite Em in Ht. apply (step_strict_priority b e l1 x l2 m HI); [rewrite Hs; exact El|exact Hm|exact Ht|].
      rewrite Ex. exact K. }
  assert (Rest : resting i1 (book_after stp (pre ++ [e])) = 0).
  { pose proof (book_traced stp (pre ++ [e]) H) as Tr'. rewrite <- book_snoc in Gone.
    assert (Any : forall s', ~ In i1 (ids (own_side s' (book_after stp (pre ++ [e]))))).
    { intros s' K. pose proof K as K'. apply in_map_iff in K' as (x & Ex & Hx).
      destruct (proj1 (Tr' s') x Hx) as [q Hq]. rewrite Ex in Hq.
      destruct (limit_inj _ _ _ _ _ _ _ _ U L1' Hq) as (<- & _). exact (Gone K). }
    unfold resting. rewrite (rmq_notin i1 (bids _) (Any Buy)), (rmq_notin i1 (asks _) (Any Sell)). reflexivity. }
  pose proof (sor_accounts stp H (pre ++ [e]) i1) as A. rewrite Rest, Hl in A.
  pose proof (submitted_one _ _ U L1' eq_refl) as S. cbn [taker_id event_qty] in S. lia.
Qed.

(* Sans borne de capacité, un ordre limit d'identifiant neuf et jamais annulé ne perd rien. *)
Lemma step_limit_lost s i p q : forall es, unique es -> In (Limit s i p q) es -> ~ In (Cancel i) es -> lost step i es = 0.
Proof.
  intros es U Hin Hc.
  assert (G : forall pre post, es = pre ++ post -> lost step i pre = 0); [|apply (G es []); rewrite app_nil_r; reflexivity].
  induction pre as [|e pre IH] using rev_ind; intros post E; [reflexivity|].
  rewrite <- app_assoc in E. unfold lost in *. rewrite lost_snoc, (IH _ E). fold (book_after step pre).
  unfold when. destruct (Nat.eqb_spec (taker_id e) i) as [Ei|_]; [|reflexivity]. rewrite Nat.add_0_l.
  assert (He : In e es) by (rewrite E; apply in_or_app; right; left; reflexivity).
  assert (C : is_cancel e = false) by (destruct e; [reflexivity|reflexivity|cbn in Ei; subst; contradiction]).
  assert (Ee : e = Limit s i p q) by (eapply unique_eq; eauto).
  destruct (Nat.eq_dec q 0) as [Q|Q]; [rewrite Ee, step_limit_refuse by auto; exact Q|]. rewrite Ee.
  apply step_limit_accept; [exact Q|]. destruct (liveb (book_after step pre) i) eqn:L; [exfalso|reflexivity].
  assert (U' : unique (pre ++ [e])) by (apply (unique_app _ post); rewrite <- app_assoc, <- E; exact U).
  apply (unique_snoc _ _ U' C). rewrite Ei.
  pose proof (book_traced step pre step_sor) as Tr. unfold liveb in L. apply orb_true_iff in L as [L|L];
    apply existsb_exists in L as (j & Hj & Ej); apply Nat.eqb_eq in Ej; subst j; apply in_map_iff in Hj as (x & Ex & Hx);
    [destruct (proj1 (Tr Buy) x Hx) as [q0 Hq]|destruct (proj1 (Tr Sell) x Hx) as [q0 Hq]];
    apply in_order_ids in Hq; try reflexivity; cbn in Hq; rewrite Ex in Hq; exact Hq.
Qed.

(* ================= Identifiants ================= *)
Section Rename.
Variable f : nat -> nat.
Hypothesis Hf : injective f.
Notation ro := (ren_ord f).

Lemma ren_eqb a b : Nat.eqb (f a) (f b) = Nat.eqb a b.
Proof. destruct (Nat.eqb_spec a b) as [->|N]; [apply Nat.eqb_refl|]. apply Nat.eqb_neq. intros E. apply N, Hf, E. Qed.
Lemma ren_match cross j : forall l q, match_ cross (f j) q (map ro l) =
  mkmres (mq (match_ cross j q l)) (map ro (mopp (match_ cross j q l))) (map (ren_trade f) (mts (match_ cross j q l))).
Proof.
  induction l as [|h t IH]; intros q; cbn; [reflexivity|]. destruct (Nat.eqb q 0); [reflexivity|].
  destruct (cross (oprice h)); [|reflexivity]. destruct (Nat.ltb q (oqty h)); [reflexivity|]. rewrite IH. reflexivity.
Qed.
Lemma ren_insert R i p q : forall l, insert R (mkord (f i) p q) (map ro l) = map ro (insert R (mkord i p q) l).
Proof. induction l as [|h t IH]; cbn; [reflexivity|]. destruct (R (oprice h) p); cbn; [rewrite IH|]; reflexivity. Qed.
Lemma ren_rm i : forall l, rm (f i) (map ro l) = map ro (rm i l).
Proof. induction l as [|h t IH]; cbn; [reflexivity|]. rewrite ren_eqb. destruct (Nat.eqb (oid h) i); cbn; [|rewrite IH]; reflexivity. Qed.
Lemma ren_rmq i : forall l, rmq (f i) (map ro l) = rmq i l.
Proof. induction l as [|h t IH]; cbn; [reflexivity|]. rewrite ren_eqb, IH. reflexivity. Qed.
Lemma ren_existsb i : forall l, existsb (Nat.eqb (f i)) (ids (map ro l)) = existsb (Nat.eqb i) (ids l).
Proof. induction l as [|h t IH]; cbn; [reflexivity|]. rewrite ren_eqb. f_equal. exact IH. Qed.
Lemma ren_live b i : liveb (ren_book f b) (f i) = liveb b i.
Proof. unfold liveb. cbn [ren_book bids asks]. rewrite !ren_existsb. reflexivity. Qed.

Lemma ren_step b e : step (ren_book f b) (ren_event f e) = ren_result f (step b e).
Proof.
  destruct e as [[|] i p q|[|] i q|i]; cbn [ren_event]; unfold step; rewrite ?ren_live; cbn [ren_book bids asks];
    rewrite ?ren_match, ?ren_rm, ?ren_rmq; try reflexivity;
    (destruct (Nat.eqb q 0 || liveb b i)%bool; [reflexivity|]); cbn [mq mopp mts]; rewrite ren_insert;
    match goal with |- context [Nat.eqb ?x 0] => destruct (Nat.eqb x 0) eqn:Z end;
    unfold ren_result, ren_book; cbn [rbook rtrades rrested rdropped bids asks]; rewrite ?Z; reflexivity.
Qed.
Lemma ren_step_cap C b e : step_cap C (ren_book f b) (ren_event f e) = ren_result f (step_cap C b e).
Proof.
  unfold step_cap. rewrite ren_step.
  assert (F : full C (ren_book f b) (ren_event f e) = full C b e)
    by (destruct e as [[|] ? ? ?|? ? ?|?]; cbn; rewrite ?length_map; reflexivity).
  rewrite F. destruct (full C b e); [|reflexivity]. destruct e; reflexivity.
Qed.
Lemma ren_run stp : (forall b e, stp (ren_book f b) (ren_event f e) = ren_result f (stp b e)) ->
  forall es b, run_e stp (ren_book f b) (map (ren_event f) es) =
               (ren_book f (fst (run_e stp b es)), map (ren_trade f) (snd (run_e stp b es))).
Proof.
  intros H. induction es as [|e t IH]; intros b; cbn [map run_e]; [reflexivity|].
  rewrite H. cbn [ren_result rbook rtrades]. rewrite IH.
  destruct (run_e stp (rbook (stp b e)) t) as [b' ts]. cbn [fst snd]. rewrite map_app. reflexivity.
Qed.
End Rename.

(* ================= Théorèmes ================= *)
Theorem step_fair_prices : fair_prices step.
Proof. exact (sor_fair_prices _ step_sor). Qed.
Theorem step_accounts_run : accounts step.
Proof. exact (sor_accounts _ step_sor). Qed.
Theorem step_no_overfill : no_overfill step.
Proof. exact (sor_no_overfill _ step_sor). Qed.
Theorem step_price_time : price_time step.
Proof. exact (sor_price_time _ step_sor). Qed.
Theorem step_id_neutral : id_neutral step.
Proof.
  intros f es Hf. pose proof (ren_run f step (ren_step f Hf) es empty) as E. unfold book_after, trades_of.
  change (ren_book f empty) with empty in E. rewrite E. split; reflexivity.
Qed.

(* Mêmes garanties pour la spécification à capacité fixe, celle que l'implantation raffine. *)
Theorem step_cap_fair_prices C : fair_prices (step_cap C).
Proof. exact (sor_fair_prices _ (step_cap_sor C)). Qed.
Theorem step_cap_accounts_run C : accounts (step_cap C).
Proof. exact (sor_accounts _ (step_cap_sor C)). Qed.
Theorem step_cap_no_overfill C : no_overfill (step_cap C).
Proof. exact (sor_no_overfill _ (step_cap_sor C)). Qed.
Theorem step_cap_price_time C : price_time (step_cap C).
Proof. exact (sor_price_time _ (step_cap_sor C)). Qed.
Theorem step_cap_id_neutral C : id_neutral (step_cap C).
Proof.
  intros f es Hf. pose proof (ren_run f (step_cap C) (ren_step_cap f Hf C) es empty) as E. unfold book_after, trades_of.
  change (ren_book f empty) with empty in E. rewrite E. split; reflexivity.
Qed.

(* Priorité prix-temps de [run], sans mention de quantité perdue : un ordre au repos n'est servi qu'une fois entièrement
   exécutés tous les ordres prioritaires non annulés. *)
Corollary run_price_time pre e s i1 p1 q1 i2 p2 q2 :
  unique (pre ++ [e]) -> has_priority pre s i1 p1 q1 i2 p2 q2 -> ~ In (Cancel i1) (pre ++ [e]) ->
  In i2 (map tm (rtrades (step (fst (run empty pre)) e))) ->
  filled i1 (snd (run empty (pre ++ [e]))) = q1.
Proof.
  intros U P C T. rewrite <- run_e_step in T |- *. apply (step_price_time pre e s i1 p1 q1 i2 p2 q2 U P T).
  apply (step_limit_lost s i1 p1 q1); [exact U|apply in_or_app; left; apply P|exact C].
Qed.

(* ================= Témoin ================= *)
(* Ventes 1 (100 x 5), 2 (100 x 4), 3 (99 x 2) ; l'achat 4 prend 3 puis entame 1 ; le marché 5 finit 1 et sert 2. *)
Definition day : list event :=
  [Limit Sell 1 100 5; Limit Sell 2 100 4; Limit Sell 3 99 2; Limit Buy 4 100 4].
Example day_book : book_after step day = mkbook [] [mkord 1 100 3; mkord 2 100 4] /\
  trades_of step day = [mktrade 4 3 99 2; mktrade 4 1 100 2].
Proof. vm_compute. split; reflexivity. Qed.
Example day_priority :
  unique (day ++ [Market Buy 5 4]) /\ has_priority day Sell 1 100 5 2 100 4 /\ ~ In (Cancel 1) (day ++ [Market Buy 5 4]) /\
  In 2 (map tm (rtrades (step (fst (run empty day)) (Market Buy 5 4)))) /\
  filled 1 (snd (run empty (day ++ [Market Buy 5 4]))) = 5 /\ filled 2 (snd (run empty (day ++ [Market Buy 5 4]))) = 1.
Proof.
  split; [unfold unique; cbn; repeat constructor; cbn; intuition discriminate|].
  split; [split; [cbn; auto|split; [cbn; auto|right; split; [reflexivity|]]]; exists [], [], [Limit Sell 3 99 2; Limit Buy 4 100 4]; reflexivity|].
  split; [cbn; intuition discriminate|]. vm_compute. auto.
Qed.
(* Comptes de l'ordre 2 : 4 déposés = 1 échangé + 0 au carnet + 3 annulés. *)
Example day_accounts : let es := day ++ [Market Buy 5 4; Cancel 2] in
  (submitted 2 es, filled 2 (trades_of step es), resting 2 (book_after step es), lost step 2 es) = (4, 1, 0, 3).
Proof. vm_compute. reflexivity. Qed.

(* Capacité 3 : mêmes échanges que [step] ; capacité 1 : l'ordre 2 est refusé, ses 4 unités sont rendues. *)
Example cap_witness : trades_of (step_cap 3) (day ++ [Market Buy 5 4]) = trades_of step (day ++ [Market Buy 5 4]) /\
  lost (step_cap 1) 2 day = 4.
Proof. vm_compute. split; reflexivity. Qed.

(* ================= Moteurs fautifs ================= *)
(* Exécution au prix de l'ordre entrant. *)
Definition step_taker_price : engine := fun b e =>
  let r := step b e in
  match e with
  | Limit _ _ p _ => mkresult (rbook r) (map (fun t => mktrade (tk t) (tm t) p (tq t)) (rtrades r)) (rrested r) (rdropped r)
  | _ => r
  end.
Theorem taker_price_refuted : ~ fair_prices step_taker_price.
Proof.
  intros H. destruct (H [Limit Sell 1 100 5] (Limit Buy 2 105 5) (mktrade 2 1 105 5)) as (s & q & _ & M);
    [vm_compute; auto|]. cbn [tm tp] in M. destruct M as [M|[]]; discriminate M.
Qed.

(* Limite du preneur ignorée : un ordre limit s'exécute comme un ordre au marché dès qu'il y a quelqu'un en face. *)
Definition step_no_limit : engine := fun b e =>
  match e with
  | Limit s i p q => match maker_side b e with [] => step b e | _ => step b (Market s i q) end
  | _ => step b e
  end.
Theorem no_limit_refuted : ~ fair_prices step_no_limit.
Proof.
  intros H. destruct (H [Limit Sell 1 110 5] (Limit Buy 2 100 5) (mktrade 2 1 110 5)) as (s & q & A & _);
    [vm_compute; auto|]. cbn in A. lia.
Qed.
(* Un ordre postérieur qui réutilise l'identifiant 2 ne justifie pas l'échange à 110 d'un achat limité à 100. *)
Example no_limit_late_reuse :
  In (mktrade 2 1 110 5) (trades_of step_no_limit [Limit Sell 1 110 5; Limit Buy 2 100 5; Market Buy 2 0]) /\
  In (mktrade 2 1 110 5) (rtrades (step_no_limit (book_after step_no_limit [Limit Sell 1 110 5]) (Limit Buy 2 100 5))) /\
  ~ (exists s q, accepts (Limit Buy 2 100 5) s 2 110 /\ In (Limit (other s) 1 110 q) [Limit Sell 1 110 5]).
Proof.
  split; [vm_compute; auto|]. split; [vm_compute; auto|]. intros (s & q & A & _). cbn in A. lia.
Qed.

(* Teneur entamé dont la quantité restante n'est pas mise à jour : chaque pas reste dans les quantités affichées,
   la suite dépasse celle de l'ordre. *)
Definition step_no_update : engine := fun b e =>
  let r := step b e in
  let old o := match rmq (oid o) (maker_side b e) with 0 => o | q => mkord (oid o) (oprice o) q end in
  mkresult (mkbook (map old (bids (rbook r))) (map old (asks (rbook r)))) (rtrades r) (rrested r) (rdropped r).
Definition twice : list event := [Limit Sell 1 100 5; Market Buy 2 3; Market Buy 3 3].
Theorem no_update_refuted : ~ no_overfill step_no_update /\ ~ accounts step_no_update.
Proof.
  split; intros H.
  - assert (U : unique twice) by (unfold unique; cbn; repeat constructor; cbn; intuition discriminate).
    specialize (H twice (Limit Sell 1 100 5) U (or_introl eq_refl) eq_refl).
    apply Nat.leb_le in H. vm_compute in H. discriminate H.
  - specialize (H twice 1). vm_compute in H. discriminate H.
Qed.

(* Teneur entamé par un achat au marché renvoyé derrière les ordres de son prix. *)
Definition step_requeue : engine := fun b e =>
  let r := step b e in
  match e, asks (rbook r) with
  | Market Buy _ _, m :: rest =>
    if existsb (fun t => Nat.eqb (tm t) (oid m)) (rtrades r)
    then mkresult (mkbook (bids (rbook r)) (insert Rask m rest)) (rtrades r) (rrested r) (rdropped r) else r
  | _, _ => r
  end.
Theorem requeue_refuted : ~ price_time step_requeue.
Proof.
  intros H.
  specialize (H [Limit Sell 1 100 5; Limit Sell 2 100 4; Market Buy 3 2] (Market Buy 4 1) Sell 1 100 5 2 100 4).
  assert (E : filled 1 (trades_of step_requeue ([Limit Sell 1 100 5; Limit Sell 2 100 4; Market Buy 3 2] ++ [Market Buy 4 1])) = 5).
  { apply H; [unfold unique; cbn; repeat constructor; cbn; intuition discriminate| |vm_compute; auto|vm_compute; reflexivity].
    split; [cbn; auto|split; [cbn; auto|right; split; [reflexivity|]]]. exists [], [], [Market Buy 3 2]. reflexivity. }
  vm_compute in E. discriminate E.
Qed.

(* À prix égal, le plus petit identifiant passe devant. *)
Fixpoint insert_id (o : ord) (l : list ord) : list ord :=
  match l with
  | [] => [o]
  | h :: t => if (Nat.ltb (oprice h) (oprice o) || (Nat.eqb (oprice h) (oprice o) && Nat.ltb (oid h) (oid o)))%bool
              then h :: insert_id o t else o :: h :: t
  end.
Definition step_by_id : engine := fun b e =>
  let r := step b e in
  mkresult (mkbook (bids (rbook r)) (fold_right insert_id [] (asks (rbook r)))) (rtrades r) (rrested r) (rdropped r).
Definition swap12 (n : nat) : nat := match n with 1 => 2 | 2 => 1 | _ => n end.
Lemma swap12_inj : injective swap12.
Proof. intros [|[|[|a]]] [|[|[|b]]] H; cbn in H; congruence. Qed.
Theorem by_id_refuted : ~ id_neutral step_by_id.
Proof.
  intros H. destruct (H swap12 [Limit Sell 2 100 1; Limit Sell 1 100 1; Market Buy 3 1] swap12_inj) as [_ E].
  vm_compute in E. discriminate E.
Qed.

Print Assumptions step_fair_prices.
Print Assumptions step_accounts_run.
Print Assumptions step_no_overfill.
Print Assumptions step_price_time.
Print Assumptions step_id_neutral.
Print Assumptions step_cap_fair_prices.
Print Assumptions step_cap_accounts_run.
Print Assumptions step_cap_no_overfill.
Print Assumptions step_cap_price_time.
Print Assumptions step_cap_id_neutral.
Print Assumptions run_price_time.
Print Assumptions day_priority.
Print Assumptions cap_witness.
Print Assumptions no_limit_late_reuse.
Print Assumptions taker_price_refuted.
Print Assumptions no_limit_refuted.
Print Assumptions no_update_refuted.
Print Assumptions requeue_refuted.
Print Assumptions by_id_refuted.
