(* Ce que chaque échange doit à chaque ordre : conservation ordre par ordre, priorité stricte, prix du teneur,
   ordre de la file après le pas, épuisement du carnet opposé par un ordre au marché.  L'invariant et la conservation des totaux ne les donnent pas :
   un moteur qui n'échange jamais sur un ordre au marché, ou qui sert plusieurs teneurs au prorata, les satisfait.
   Aucun axiome. *)
From Stdlib Require Import List Arith Lia Bool Sorting.Sorted.
Import ListNotations.
From AizelinMatching Require Import Matching.

(* Quantité échangée par le teneur [i]. *)
Definition traded (i : nat) (ts : list trade) : nat := sumt (filter (fun t => Nat.eqb (tm t) i) ts).

Definition taker_id (e : event) : nat := match e with Limit _ i _ _ => i | Market _ i _ => i | Cancel i => i end.

Lemma rmq_notin i l : ~ In i (ids l) -> rmq i l = 0.
Proof.
  induction l as [|h t IH]; cbn; [reflexivity|]. intros H.
  destruct (Nat.eqb_spec (oid h) i) as [E|E]; [exfalso; apply H; left; exact E|]. apply IH. intros Hi. apply H. right. exact Hi.
Qed.

Lemma traded_notin i ts : ~ In i (map tm ts) -> traded i ts = 0.
Proof.
  unfold traded. induction ts as [|h t IH]; cbn; [reflexivity|]. intros H.
  destruct (Nat.eqb_spec (tm h) i) as [E|E]; [exfalso; apply H; left; exact E|]. apply IH. intros Hi. apply H. right. exact Hi.
Qed.

Lemma match_tm_sub cross tk q opp i : In i (map tm (mts (match_ cross tk q opp))) -> In i (ids opp).
Proof.
  intros H. apply in_map_iff in H as [t [Ht Hin]]. destruct (match_trades_in _ _ _ _ _ Hin) as [y [Hy [_ Hm]]].
  subst i. rewrite Hm. apply in_map. exact Hy.
Qed.

Lemma match_left_sub cross tk q opp i : In i (ids (mopp (match_ cross tk q opp))) -> In i (ids opp).
Proof.
  intros H. apply in_map_iff in H as [o [Ho Hin]]. destruct (match_sub _ _ _ _ _ Hin) as [y [Hy [Hid _]]].
  subst i. rewrite Hid. apply in_map. exact Hy.
Qed.

(* ================= Sur un côté ================= *)
Lemma match_per_order cross tk i : forall opp q, NoDup (ids opp) ->
  rmq i opp = rmq i (mopp (match_ cross tk q opp)) + traded i (mts (match_ cross tk q opp)).
Proof.
  induction opp as [|m rest IH]; intros q Hn; cbn [match_]; [reflexivity|].
  destruct (Nat.eqb q 0); [cbn; unfold traded; cbn; lia|].
  destruct (cross (oprice m)); [|cbn; unfold traded; cbn; lia].
  inversion Hn as [|? ? Hm Hr]; subst.
  destruct (Nat.ltb_spec q (oqty m)) as [Hlt|Hge].
  - unfold traded. cbn. destruct (Nat.eqb_spec (oid m) i); cbn; lia.
  - specialize (IH (q - oqty m) Hr). cbn [mopp mts]. unfold traded in *. cbn [rmq filter tm].
    destruct (Nat.eqb_spec (oid m) i) as [E|E]; cbn [sumt tq]; [|exact IH].
    subst i. rewrite (rmq_notin (oid m) (mopp _)) by (intros H; apply Hm; eapply match_left_sub; exact H).
    fold (traded (oid m) (mts (match_ cross tk (q - oqty m) rest))).
    rewrite traded_notin by (intros H; apply Hm; eapply match_tm_sub; exact H). lia.
Qed.

(* Un teneur placé derrière [m] n'est servi que si [m] a quitté le carnet. *)
Lemma match_strict cross tk m y l2 : forall l1 q, NoDup (ids (l1 ++ m :: l2)) -> In y l2 ->
  In (oid y) (map tm (mts (match_ cross tk q (l1 ++ m :: l2)))) ->
  ~ In (oid m) (ids (mopp (match_ cross tk q (l1 ++ m :: l2)))).
Proof.
  induction l1 as [|h l1 IH]; intros q Hn Hy Ht; cbn [app match_] in *;
    destruct (Nat.eqb q 0); try (cbn in Ht; contradiction).
  - destruct (cross (oprice m)); [|cbn in Ht; contradiction].
    inversion Hn as [|? ? Hm Hr]; subst.
    destruct (Nat.ltb q (oqty m)).
    + cbn in Ht. destruct Ht as [E|[]]. exfalso. apply Hm. rewrite E. apply in_map. exact Hy.
    + cbn [mopp]. intros H. apply Hm. eapply match_left_sub. exact H.
  - destruct (cross (oprice h)); [|cbn in Ht; contradiction].
    cbn [ids map] in Hn. inversion Hn as [|? ? Hh Hr]; subst.
    assert (Hyl : In (oid y) (map oid (l1 ++ m :: l2))) by (apply in_map, in_or_app; right; right; exact Hy).
    destruct (Nat.ltb q (oqty h)).
    + cbn in Ht. destruct Ht as [E|[]]. exfalso. apply Hh. rewrite E. exact Hyl.
    + cbn [mopp mts map tm] in *. destruct Ht as [E|Ht]; [exfalso; apply Hh; rewrite E; exact Hyl|].
      apply IH; assumption.
Qed.

Lemma match_taker cross tk : forall opp q, Forall (fun t => tk = Matching.tk t) (mts (match_ cross tk q opp)).
Proof.
  induction opp as [|m rest IH]; intros q; cbn; [constructor|].
  destruct (Nat.eqb q 0); [constructor|]. destruct (cross (oprice m)); [|constructor].
  destruct (Nat.ltb q (oqty m)); cbn; repeat constructor. apply IH.
Qed.

(* ================= Sur un pas ================= *)
(* Les trois formes d'un pas vues du côté consommé : rien, ou l'appariement de ce côté. *)
Lemma step_maker_cases b e :
  (rtrades (step b e) = [] /\ maker_side (rbook (step b e)) e = maker_side b e) \/
  (exists cross q, rtrades (step b e) = mts (match_ cross (taker_id e) q (maker_side b e)) /\
                   maker_side (rbook (step b e)) e = mopp (match_ cross (taker_id e) q (maker_side b e))).
Proof.
  destruct e as [[|] i p q|[|] i q|i]; unfold step, maker_side, taker_id.
  - destruct (Nat.eqb q 0 || liveb b i)%bool; [left; auto|]. right. exists (fun a => Nat.leb a p), q. split; reflexivity.
  - destruct (Nat.eqb q 0 || liveb b i)%bool; [left; auto|]. right. exists (fun a => Nat.leb p a), q. split; reflexivity.
  - right. exists (fun _ => true), q. split; reflexivity.
  - right. exists (fun _ => true), q. split; reflexivity.
  - left. auto.
Qed.

Lemma maker_side_nodup b e : Inv b -> NoDup (ids (maker_side b e)).
Proof.
  intros H. destruct e as [[|] ? ? ?|[|] ? ?|?]; cbn; try constructor; apply H.
Qed.

(* Conservation ordre par ordre : la quantité au repos sous chaque identifiant du côté consommé ne diminue que de ce
   qui figure à son nom dans les échanges. *)
Theorem step_conserve_per_order b e i : Inv b ->
  rmq i (maker_side b e) = rmq i (maker_side (rbook (step b e)) e) + traded i (rtrades (step b e)).
Proof.
  intros HI. destruct (step_maker_cases b e) as [[Ht Hs]|(cross & q & Ht & Hs)]; rewrite Ht, Hs.
  - unfold traded. cbn. lia.
  - apply match_per_order, maker_side_nodup, HI.
Qed.

(* Priorité stricte : pas de partage entre teneurs.  Un ordre placé derrière [m] (moins bon prix, ou même prix et
   arrivé après) n'échange que si [m] est entièrement exécuté. *)
Theorem step_strict_priority b e l1 m l2 y : Inv b -> maker_side b e = l1 ++ m :: l2 -> In y l2 ->
  In (oid y) (map tm (rtrades (step b e))) -> ~ In (oid m) (ids (maker_side (rbook (step b e)) e)).
Proof.
  intros HI Hs Hy Ht. destruct (step_maker_cases b e) as [[E _]|(cross & q & Et & Es)].
  - rewrite E in Ht. contradiction.
  - rewrite Es. rewrite Et in Ht. pose proof (maker_side_nodup b e HI) as Hn. rewrite Hs in *.
    exact (match_strict cross (taker_id e) m y l2 l1 q Hn Hy Ht).
Qed.

(* Chaque échange porte l'identifiant du preneur, celui d'un ordre du côté consommé et le prix de cet ordre. *)
Theorem step_trade_maker_price b e :
  Forall (fun t => tk t = taker_id e /\ exists m, In m (maker_side b e) /\ tm t = oid m /\ tp t = oprice m)
         (rtrades (step b e)).
Proof.
  destruct (step_maker_cases b e) as [[E _]|(cross & q & Et & _)]; [rewrite E; constructor|].
  rewrite Et. apply Forall_forall. intros t Ht. split.
  - symmetry. exact (proj1 (Forall_forall _ _) (match_taker cross (taker_id e) (maker_side b e) q) t Ht).
  - destruct (match_trades_in _ _ _ _ _ Ht) as [m [Hm [Hp Hi]]]. eauto.
Qed.

(* Un ordre au marché n'abandonne de quantité que s'il ne reste personne en face. *)
Theorem step_market_exhausts b s i q : 0 < rdropped (step b (Market s i q)) ->
  maker_side (rbook (step b (Market s i q))) (Market s i q) = [].
Proof.
  destruct s; unfold step, maker_side; cbn [rbook rdropped bids asks]; intros H;
    [destruct (match_cross (fun _ => true) i (asks b) q) as [_ C]|destruct (match_cross (fun _ => true) i (bids b) q) as [_ C]];
    destruct C as [C|[C|(m & r & _ & C)]]; solve [lia | exact C | discriminate].
Qed.

(* ================= Ce que le pas ne doit pas faire ================= *)
(* Les propriétés ci-dessus et la conservation restent vraies d'un moteur qui refuserait tout ordre limit, ou qui viderait
   le carnet à chaque annulation.  Les trois théorèmes suivants excluent ces deux moteurs. *)
Definition own_side (s : side) (b : book) : list ord := match s with Buy => bids b | Sell => asks b end.
Definition own_rank (s : side) : nat -> nat -> bool := match s with Buy => Rbid | Sell => Rask end.

(* Un ordre limit de quantité non nulle et d'identifiant libre est accepté : rien n'est abandonné et, de son côté, le carnet
   gagne le reliquat (s'il est non nul) et rien d'autre. *)
Theorem step_limit_accept b s i p q : q <> 0 -> liveb b i = false ->
  rdropped (step b (Limit s i p q)) = 0 /\
  own_side s (rbook (step b (Limit s i p q))) =
    (if Nat.eqb (rrested (step b (Limit s i p q))) 0 then own_side s b
     else insert (own_rank s) (mkord i p (rrested (step b (Limit s i p q)))) (own_side s b)).
Proof.
  intros Hq Hl. apply Nat.eqb_neq in Hq. destruct s; unfold step; rewrite Hq, Hl; cbn; split; reflexivity.
Qed.

(* Un ordre au marché ne pose rien et ne touche pas à son propre côté. *)
Theorem step_market_own_side b s i q :
  rrested (step b (Market s i q)) = 0 /\ own_side s (rbook (step b (Market s i q))) = own_side s b.
Proof. destruct s; split; reflexivity. Qed.

Lemma rm_filter i l : NoDup (ids l) -> rm i l = filter (fun o => negb (Nat.eqb (oid o) i)) l.
Proof.
  induction l as [|h t IH]; cbn; [reflexivity|]. intros Hn. inversion Hn as [|? ? Hh Ht]; subst.
  destruct (Nat.eqb_spec (oid h) i) as [E|E]; cbn [negb]; [|rewrite IH by exact Ht; reflexivity].
  subst i. clear IH Hn Ht. induction t as [|a t IH]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec (oid a) (oid h)) as [F|F]; [exfalso; apply Hh; left; exact F|]. cbn [negb].
  f_equal. apply IH. intros H. apply Hh. right. exact H.
Qed.

(* Une annulation retire l'ordre désigné et lui seul, sans changer l'ordre des autres. *)
Theorem step_cancel_only b i : Inv b ->
  bids (rbook (step b (Cancel i))) = filter (fun o => negb (Nat.eqb (oid o) i)) (bids b) /\
  asks (rbook (step b (Cancel i))) = filter (fun o => negb (Nat.eqb (oid o) i)) (asks b).
Proof. intros HI. cbn. split; apply rm_filter; [exact (inv_nb _ HI)|exact (inv_na _ HI)]. Qed.

(* ================= Ordre des ordres restés au carnet ================= *)
(* [queue_kept l l'] : la file [l'] est un suffixe de la file [l], dont seul le premier ordre peut avoir perdu de la quantité.
   Un teneur entamé reste donc en tête, avec son identifiant et son prix. *)
Definition queue_kept (l l' : list ord) : Prop := exists k,
  l' = skipn k l \/
  exists m rest q, skipn k l = m :: rest /\ 0 < q < oqty m /\ l' = mkord (oid m) (oprice m) q :: rest.

Lemma match_queue_kept cross tk : forall opp q, queue_kept opp (mopp (match_ cross tk q opp)).
Proof.
  induction opp as [|m rest IH]; intros q; cbn [match_].
  - exists 0. left. reflexivity.
  - destruct (Nat.eqb_spec q 0) as [E|E]; [exists 0; left; reflexivity|].
    destruct (cross (oprice m)); [|exists 0; left; reflexivity].
    destruct (Nat.ltb_spec q (oqty m)) as [Hlt|Hge].
    + exists 0. right. exists m, rest, (oqty m - q). cbn. repeat split; lia.
    + destruct (IH (q - oqty m)) as [k Hk]. exists (S k). exact Hk.
Qed.

(* Côté consommé d'un pas.  Le côté propre est fixé par [step_limit_accept], [step_limit_refuse] et [step_market_own_side],
   une annulation par [step_cancel_only] ([maker_side] est vide pour elle). *)
Theorem step_queue_kept b e : queue_kept (maker_side b e) (maker_side (rbook (step b e)) e).
Proof.
  destruct (step_maker_cases b e) as [[_ Hs]|(cross & q & _ & Hs)]; rewrite Hs.
  - exists 0. left. reflexivity.
  - apply match_queue_kept.
Qed.

(* Un ordre limit refusé (quantité nulle ou identifiant pris) laisse le carnet intact. *)
Theorem step_limit_refuse b s i p q : q = 0 \/ liveb b i = true -> step b (Limit s i p q) = mkresult b [] 0 q.
Proof.
  intros H. assert (E : (Nat.eqb q 0 || liveb b i)%bool = true).
  { destruct H as [->| ->]; [reflexivity|apply orb_true_r]. }
  destruct s; unfold step; rewrite E; reflexivity.
Qed.

Print Assumptions step_conserve_per_order.
Print Assumptions step_strict_priority.
Print Assumptions step_trade_maker_price.
Print Assumptions step_market_exhausts.
Print Assumptions step_limit_accept.
Print Assumptions step_market_own_side.
Print Assumptions step_cancel_only.
Print Assumptions step_queue_kept.
Print Assumptions step_limit_refuse.
