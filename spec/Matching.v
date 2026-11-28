(* Moteur d'appariement : carnet à limites, priorité prix-temps.
   Spécification fonctionnelle et invariants (jalon 1).  Bibliothèque standard seule, aucun axiome. *)
From Stdlib Require Import List Arith Lia Bool Sorting.Sorted.
Import ListNotations.

(* ---------- Données ---------- *)
Record ord := mkord { oid : nat; oprice : nat; oqty : nat }.
Record trade := mktrade { tk : nat; tm : nat; tp : nat; tq : nat }.   (* preneur, teneur, prix du teneur, quantité *)

Definition pos (o : ord) : Prop := 0 < oqty o.
Definition ids (l : list ord) : list nat := map oid l.
Fixpoint sumq (l : list ord) : nat := match l with [] => 0 | o :: t => oqty o + sumq t end.
Fixpoint sumt (l : list trade) : nat := match l with [] => 0 | t :: r => tq t + sumt r end.

(* Ordre de priorité des prix : R a b = vrai si un ordre de prix a passe avant (ou à égalité de) un ordre de prix b. *)
Definition Rask (a b : nat) : bool := Nat.leb a b.     (* ventes : prix croissant *)
Definition Rbid (a b : nat) : bool := Nat.leb b a.     (* achats : prix décroissant *)
Definition rp (R : nat -> nat -> bool) (a b : ord) : Prop := R (oprice a) (oprice b) = true.
Definition sorted (R : nat -> nat -> bool) (l : list ord) : Prop := StronglySorted (rp R) l.

(* ---------- Appariement contre un côté du carnet ---------- *)
Record mres := mkmres { mq : nat; mopp : list ord; mts : list trade }.

(* [match_ cross taker q opp] : le preneur de quantité [q] consomme [opp] dans l'ordre de la liste tant que [cross] accepte le prix. *)
Fixpoint match_ (cross : nat -> bool) (taker : nat) (q : nat) (opp : list ord) : mres :=
  match opp with
  | [] => mkmres q [] []
  | m :: rest =>
    if Nat.eqb q 0 then mkmres 0 opp []
    else if cross (oprice m) then
      if Nat.ltb q (oqty m) then
        mkmres 0 (mkord (oid m) (oprice m) (oqty m - q) :: rest) [mktrade taker (oid m) (oprice m) q]
      else
        let r := match_ cross taker (q - oqty m) rest in
        mkmres (mq r) (mopp r) (mktrade taker (oid m) (oprice m) (oqty m) :: mts r)
    else mkmres q opp []
  end.

(* ---------- Insertion et retrait ---------- *)
(* Un nouvel ordre se place après tous les ordres de même prix (priorité temps) et avant les ordres de moindre priorité. *)
Fixpoint insert (R : nat -> nat -> bool) (o : ord) (l : list ord) : list ord :=
  match l with
  | [] => [o]
  | h :: t => if R (oprice h) (oprice o) then h :: insert R o t else o :: h :: t
  end.

Fixpoint rm (i : nat) (l : list ord) : list ord :=
  match l with [] => [] | h :: t => if Nat.eqb (oid h) i then t else h :: rm i t end.
Fixpoint rmq (i : nat) (l : list ord) : nat :=
  match l with [] => 0 | h :: t => if Nat.eqb (oid h) i then oqty h else rmq i t end.

(* ---------- Carnet, événements, pas ---------- *)
Record book := mkbook { bids : list ord; asks : list ord }.
Inductive side := Buy | Sell.
Inductive event := Limit (s : side) (i p q : nat) | Market (s : side) (i q : nat) | Cancel (i : nat).
Record result := mkresult { rbook : book; rtrades : list trade; rrested : nat; rdropped : nat }.

Definition empty : book := mkbook [] [].
Definition total (b : book) : nat := sumq (bids b) + sumq (asks b).
Definition liveb (b : book) (i : nat) : bool :=
  existsb (Nat.eqb i) (ids (bids b)) || existsb (Nat.eqb i) (ids (asks b)).

Definition step (b : book) (e : event) : result :=
  match e with
  | Limit Buy i p q =>
    if Nat.eqb q 0 || liveb b i then mkresult b [] 0 q
    else let r := match_ (fun a => Nat.leb a p) i q (asks b) in
         mkresult (mkbook (if Nat.eqb (mq r) 0 then bids b else insert Rbid (mkord i p (mq r)) (bids b)) (mopp r))
                  (mts r) (mq r) 0
  | Limit Sell i p q =>
    if Nat.eqb q 0 || liveb b i then mkresult b [] 0 q
    else let r := match_ (fun a => Nat.leb p a) i q (bids b) in
         mkresult (mkbook (mopp r) (if Nat.eqb (mq r) 0 then asks b else insert Rask (mkord i p (mq r)) (asks b)))
                  (mts r) (mq r) 0
  | Market Buy i q =>
    let r := match_ (fun _ => true) i q (asks b) in mkresult (mkbook (bids b) (mopp r)) (mts r) 0 (mq r)
  | Market Sell i q =>
    let r := match_ (fun _ => true) i q (bids b) in mkresult (mkbook (mopp r) (asks b)) (mts r) 0 (mq r)
  | Cancel i =>
    mkresult (mkbook (rm i (bids b)) (rm i (asks b))) [] 0 (rmq i (bids b) + rmq i (asks b))
  end.

Fixpoint run (b : book) (es : list event) : book * list trade :=
  match es with
  | [] => (b, [])
  | e :: t => let r := step b e in
              let '(b', ts) := run (rbook r) t in (b', rtrades r ++ ts)
  end.

(* ---------- Invariant du carnet ---------- *)
Record Inv (b : book) : Prop := {
  inv_sb : sorted Rbid (bids b);
  inv_sa : sorted Rask (asks b);
  inv_pb : Forall pos (bids b);
  inv_pa : Forall pos (asks b);
  inv_nb : NoDup (ids (bids b));
  inv_na : NoDup (ids (asks b));
  inv_disj : forall i, In i (ids (bids b)) -> ~ In i (ids (asks b));
  inv_nc : forall x y, In x (bids b) -> In y (asks b) -> oprice x < oprice y   (* pas de croisement *)
}.

Arguments Nat.ltb : simpl never.
Arguments Nat.leb : simpl never.
Arguments Nat.eqb : simpl never.
Hint Resolve or_introl or_intror : core.
(* ================= Lemmes sur match_ ================= *)
Lemma match_conserve : forall cross tk opp q,
  q = mq (match_ cross tk q opp) + sumt (mts (match_ cross tk q opp)) /\
  sumq opp = sumq (mopp (match_ cross tk q opp)) + sumt (mts (match_ cross tk q opp)).
Proof.
  intros cross tk. induction opp as [|m rest IH]; intros q; cbn.
  - lia.
  - destruct (Nat.eqb_spec q 0) as [->|Hq]; cbn; [lia|].
    destruct (cross (oprice m)); cbn; [|lia].
    destruct (Nat.ltb_spec q (oqty m)) as [Hlt|Hge]; cbn; [lia|].
    specialize (IH (q - oqty m)). lia.
Qed.

Lemma match_sub : forall cross tk opp q y, In y (mopp (match_ cross tk q opp)) ->
  exists y0, In y0 opp /\ oid y = oid y0 /\ oprice y = oprice y0.
Proof.
  intros cross tk. induction opp as [|m rest IH]; intros q y Hy; cbn in Hy.
  - contradiction.
  - destruct (Nat.eqb_spec q 0) as [->|Hq]; cbn in Hy.
    + exists y. auto.
    + destruct (cross (oprice m)) eqn:Hc; cbn in Hy; [|exists y; auto].
      destruct (Nat.ltb_spec q (oqty m)) as [Hlt|Hge]; cbn in Hy.
      * destruct Hy as [<-|Hy].
        -- exists m. cbn. auto.
        -- exists y. split; [right; exact Hy|auto].
      * destruct (IH _ _ Hy) as [y0 [H1 H2]]. exists y0. split; [right; exact H1|exact H2].
Qed.

Lemma match_ids : forall cross tk opp q, exists k,
  ids (mopp (match_ cross tk q opp)) = skipn k (ids opp) /\
  map tm (mts (match_ cross tk q opp)) = firstn (length (mts (match_ cross tk q opp))) (ids opp) /\
  (k = length (mts (match_ cross tk q opp)) \/ S k = length (mts (match_ cross tk q opp))).
Proof.
  intros cross tk. induction opp as [|m rest IH]; intros q; cbn.
  - exists 0. auto.
  - destruct (Nat.eqb_spec q 0) as [->|Hq]; cbn.
    + exists 0. auto.
    + destruct (cross (oprice m)); cbn; [|exists 0; auto].
      destruct (Nat.ltb_spec q (oqty m)) as [Hlt|Hge]; cbn.
      * exists 0. auto.
      * destruct (IH (q - oqty m)) as [k [H1 [H2 H3]]].
        exists (S k). unfold ids in *. cbn. rewrite H1. rewrite <- H2. split; [reflexivity|]. split; [reflexivity|].
        destruct H3; [left|right]; lia.
Qed.

Lemma match_sorted : forall R cross tk opp q, sorted R opp -> sorted R (mopp (match_ cross tk q opp)).
Proof.
  intros R cross tk. induction opp as [|m rest IH]; intros q Hs; cbn; auto.
  destruct (Nat.eqb_spec q 0); cbn; auto.
  destruct (cross (oprice m)); cbn; auto.
  destruct (Nat.ltb_spec q (oqty m)); cbn.
  - inversion Hs; subst. constructor; assumption.
  - apply IH. inversion Hs; assumption.
Qed.

Lemma match_trades_in : forall cross tk opp q t, In t (mts (match_ cross tk q opp)) ->
  exists y, In y opp /\ tp t = oprice y /\ tm t = oid y.
Proof.
  intros cross tk. induction opp as [|m rest IH]; intros q t Ht; cbn in Ht.
  - contradiction.
  - destruct (Nat.eqb_spec q 0) as [->|Hq]; cbn in Ht; [contradiction|].
    destruct (cross (oprice m)); cbn in Ht; [|contradiction].
    destruct (Nat.ltb_spec q (oqty m)) as [Hlt|Hge]; cbn in Ht.
    + destruct Ht as [<-|[]]. exists m. cbn. auto.
    + destruct Ht as [<-|Ht].
      * exists m. cbn. auto.
      * destruct (IH _ _ Ht) as [y [H1 H2]]. exists y. split; [right; exact H1|exact H2].
Qed.

Lemma match_trades_sorted : forall R cross tk opp q, sorted R opp ->
  StronglySorted (fun t1 t2 => R (tp t1) (tp t2) = true) (mts (match_ cross tk q opp)).
Proof.
  intros R cross tk. induction opp as [|m rest IH]; intros q Hs; cbn; try constructor.
  destruct (Nat.eqb_spec q 0); cbn; try constructor.
  destruct (cross (oprice m)); cbn; try constructor.
  destruct (Nat.ltb_spec q (oqty m)); cbn.
  - constructor; constructor.
  - inversion Hs as [|? ? Hs1 Hf]; subst.
    constructor; [apply IH; exact Hs1|].
    rewrite Forall_forall in Hf |- *. intros t Ht.
    destruct (match_trades_in _ _ _ _ _ Ht) as [y [H1 [H2 H3]]].
    cbn. rewrite H2. apply Hf. exact H1.
Qed.

Lemma match_cross : forall cross tk opp q,
  Forall (fun t => cross (tp t) = true) (mts (match_ cross tk q opp)) /\
  (mq (match_ cross tk q opp) = 0 \/ mopp (match_ cross tk q opp) = [] \/
   exists m rest', mopp (match_ cross tk q opp) = m :: rest' /\ cross (oprice m) = false).
Proof.
  intros cross tk. induction opp as [|m rest IH]; intros q; cbn.
  - split; [constructor|auto].
  - destruct (Nat.eqb_spec q 0) as [->|Hq]; cbn; [split; [constructor|auto]|].
    destruct (cross (oprice m)) eqn:Hc; cbn.
    + destruct (Nat.ltb_spec q (oqty m)) as [Hlt|Hge]; cbn.
      * split; [constructor; [exact Hc|constructor]|auto].
      * destruct (IH (q - oqty m)) as [H1 H2]. split; [constructor; assumption|exact H2].
    + split; [constructor|]. right; right. exists m, rest. auto.
Qed.

Lemma match_pos : forall cross tk opp q, Forall pos opp ->
  Forall pos (mopp (match_ cross tk q opp)) /\ Forall (fun t => 0 < tq t) (mts (match_ cross tk q opp)).
Proof.
  intros cross tk. induction opp as [|m rest IH]; intros q Hp; cbn; [split; constructor|].
  inversion Hp as [|? ? Hm Hr]; subst. unfold pos in Hm.
  destruct (Nat.eqb_spec q 0) as [->|Hq]; cbn; [split; [exact Hp|constructor]|].
  destruct (cross (oprice m)); cbn; [|split; [exact Hp|constructor]].
  destruct (Nat.ltb_spec q (oqty m)) as [Hlt|Hge]; cbn.
  - split; constructor; [unfold pos; cbn; lia|exact Hr|cbn; lia|constructor].
  - destruct (IH (q - oqty m) Hr) as [H1 H2]. split; [exact H1|]. constructor; [cbn; lia|exact H2].
Qed.

Lemma skipn_in {A} (l : list A) k x : In x (skipn k l) -> In x l.
Proof. revert k; induction l as [|a l IH]; intros [|k] H; cbn in *; auto. right. eauto. Qed.
Lemma skipn_nodup {A} (l : list A) k : NoDup l -> NoDup (skipn k l).
Proof. revert k; induction l as [|a l IH]; intros [|k] H; cbn; auto. inversion H; subst. auto. Qed.

(* Faits regroupés sur le côté consommé. *)
Lemma match_facts : forall R cross tk opp q, sorted R opp -> Forall pos opp -> NoDup (ids opp) ->
  let o' := mopp (match_ cross tk q opp) in
  sorted R o' /\ Forall pos o' /\ NoDup (ids o') /\ (forall j, In j (ids o') -> In j (ids opp)) /\
  (forall y, In y o' -> exists y0, In y0 opp /\ oprice y = oprice y0).
Proof.
  intros R cross tk opp q Hs Hp Hn o'. subst o'.
  destruct (match_ids cross tk opp q) as [k [Hk _]].
  repeat split.
  - apply match_sorted; exact Hs.
  - apply (match_pos cross tk opp q Hp).
  - rewrite Hk. apply skipn_nodup; exact Hn.
  - intros j Hj. rewrite Hk in Hj. eapply skipn_in; eauto.
  - intros y Hy. destruct (match_sub _ _ _ _ _ Hy) as [y0 [H1 [H2 H3]]]. eauto.
Qed.

(* ================= Lemmes sur insert et rm ================= *)
Lemma insert_in R o l x : In x (insert R o l) <-> o = x \/ In x l.
Proof.
  induction l as [|h t IH]; cbn.
  - split; intros [H|H]; auto; contradiction.
  - destruct (R (oprice h) (oprice o)); cbn; [rewrite IH|]; tauto.
Qed.

Section Ins.
  Variable R : nat -> nat -> bool.
  Hypothesis Rtrans : forall a b c, R a b = true -> R b c = true -> R a c = true.
  Hypothesis Rtotal : forall a b, R a b = false -> R b a = true.

  Lemma insert_sorted o l : sorted R l -> sorted R (insert R o l).
  Proof.
    induction l as [|h t IH]; intros Hs; cbn.
    - constructor; constructor.
    - inversion Hs as [|? ? Hs1 Hf]; subst.
      destruct (R (oprice h) (oprice o)) eqn:Hho.
      + constructor; [apply IH; exact Hs1|].
        rewrite Forall_forall in Hf |- *. intros x Hx. apply insert_in in Hx as [<-|Hx]; [exact Hho|apply Hf; exact Hx].
      + constructor; [exact Hs|].
        constructor; [unfold rp; apply Rtotal; exact Hho|].
        rewrite Forall_forall in Hf |- *. intros x Hx. unfold rp in *.
        apply Rtotal in Hho. eapply Rtrans; [exact Hho|apply Hf; exact Hx].
  Qed.

  (* Priorité temps : [o] vient après tous les ordres de priorité supérieure ou égale, avant tous les autres. *)
  Lemma insert_time_priority o l : sorted R l -> exists l1 l2,
    l = l1 ++ l2 /\ insert R o l = l1 ++ o :: l2 /\
    Forall (fun h => R (oprice h) (oprice o) = true) l1 /\ Forall (fun h => R (oprice h) (oprice o) = false) l2.
  Proof.
    induction l as [|h t IH]; intros Hs; cbn.
    - exists [], []. auto.
    - inversion Hs as [|? ? Hs1 Hf]; subst.
      destruct (R (oprice h) (oprice o)) eqn:Hho.
      + destruct (IH Hs1) as [l1 [l2 [H1 [H2 [H3 H4]]]]].
        exists (h :: l1), l2. cbn. rewrite H2, H1. repeat split; auto.
      + exists [], (h :: t). cbn. repeat split; auto. constructor; [exact Hho|].
        rewrite Forall_forall in Hf |- *. intros x Hx.
        destruct (R (oprice x) (oprice o)) eqn:Hxo; [|reflexivity].
        exfalso. specialize (Hf x Hx). unfold rp in Hf. rewrite (Rtrans _ _ _ Hf Hxo) in Hho. discriminate.
  Qed.
End Ins.

Lemma Rask_trans : forall a b c, Rask a b = true -> Rask b c = true -> Rask a c = true.
Proof. unfold Rask; intros a b c; rewrite !Nat.leb_le; lia. Qed.
Lemma Rask_total : forall a b, Rask a b = false -> Rask b a = true.
Proof. unfold Rask; intros a b; rewrite Nat.leb_gt, Nat.leb_le; lia. Qed.
Lemma Rbid_trans : forall a b c, Rbid a b = true -> Rbid b c = true -> Rbid a c = true.
Proof. unfold Rbid; intros a b c; rewrite !Nat.leb_le; lia. Qed.
Lemma Rbid_total : forall a b, Rbid a b = false -> Rbid b a = true.
Proof. unfold Rbid; intros a b; rewrite Nat.leb_gt, Nat.leb_le; lia. Qed.

Lemma insert_sumq R o l : sumq (insert R o l) = oqty o + sumq l.
Proof. induction l as [|h t IH]; cbn; [lia|]. destruct (R (oprice h) (oprice o)); cbn; lia. Qed.

Lemma insert_pos R o l : pos o -> Forall pos l -> Forall pos (insert R o l).
Proof.
  intros Ho Hl. rewrite Forall_forall in *. intros x Hx. apply insert_in in Hx as [<-|Hx]; auto.
Qed.

Lemma insert_ids_in R o l j : In j (ids (insert R o l)) <-> j = oid o \/ In j (ids l).
Proof.
  unfold ids. rewrite !in_map_iff. split.
  - intros [x [<- Hx]]. apply insert_in in Hx as [<-|Hx]; [auto|right; exists x; auto].
  - intros [->|[x [<- Hx]]]; [exists o; split; [reflexivity|apply insert_in; auto]|exists x; split; [reflexivity|apply insert_in; auto]].
Qed.

Lemma insert_nodup R o l : ~ In (oid o) (ids l) -> NoDup (ids l) -> NoDup (ids (insert R o l)).
Proof.
  induction l as [|h t IH]; intros Hn Hd; cbn.
  - constructor; [cbn; auto|constructor].
  - destruct (R (oprice h) (oprice o)).
    + cbn. inversion Hd; subst. constructor.
      * rewrite insert_ids_in. intros [E|E]; [apply Hn; left; auto|contradiction].
      * apply IH; [intros E; apply Hn; right; exact E|assumption].
    + cbn. constructor; [|exact Hd]. intros [E|E]; apply Hn; [left; auto|right; exact E].
Qed.

Lemma rm_sub i l x : In x (rm i l) -> In x l.
Proof. induction l as [|h t IH]; cbn; [auto|]. destruct (Nat.eqb (oid h) i); [auto|]. intros [->|H]; auto. Qed.

Lemma rm_sorted R i l : sorted R l -> sorted R (rm i l).
Proof.
  induction l as [|h t IH]; cbn; [auto|]. intros Hs. inversion Hs as [|? ? Hs1 Hf]; subst.
  destruct (Nat.eqb (oid h) i); [exact Hs1|].
  constructor; [apply IH; exact Hs1|]. rewrite Forall_forall in *. intros x Hx. apply Hf. eapply rm_sub; eauto.
Qed.

Lemma rm_pos i l : Forall pos l -> Forall pos (rm i l).
Proof. rewrite !Forall_forall. intros H x Hx. apply H. eapply rm_sub; eauto. Qed.

Lemma rm_nodup i l : NoDup (ids l) -> NoDup (ids (rm i l)).
Proof.
  induction l as [|h t IH]; cbn; [auto|]. intros Hd. inversion Hd; subst.
  destruct (Nat.eqb (oid h) i); [assumption|]. cbn. constructor; [|apply IH; assumption].
  intros Hin. apply H1. unfold ids in *. apply in_map_iff in Hin as [x [Hx Hx']]. apply in_map_iff. exists x. split; [exact Hx|eapply rm_sub; eauto].
Qed.

Lemma rm_gone i l : NoDup (ids l) -> ~ In i (ids (rm i l)).
Proof.
  induction l as [|h t IH]; cbn; [auto|]. intros Hd. inversion Hd; subst.
  destruct (Nat.eqb_spec (oid h) i) as [E|E]; [subst; assumption|].
  cbn. intros [E2|E2]; [apply E; exact E2|]. apply (IH H2). exact E2.
Qed.

Lemma rm_sum i l : sumq l = sumq (rm i l) + rmq i l.
Proof. induction l as [|h t IH]; cbn; [lia|]. destruct (Nat.eqb (oid h) i); cbn; lia. Qed.

Lemma liveb_false b i : liveb b i = false -> ~ In i (ids (bids b)) /\ ~ In i (ids (asks b)).
Proof.
  unfold liveb. rewrite orb_false_iff. intros [H1 H2]. split; intros Hin.
  - assert (existsb (Nat.eqb i) (ids (bids b)) = true) by (apply existsb_exists; exists i; split; [exact Hin|apply Nat.eqb_refl]). congruence.
  - assert (existsb (Nat.eqb i) (ids (asks b)) = true) by (apply existsb_exists; exists i; split; [exact Hin|apply Nat.eqb_refl]). congruence.
Qed.

(* ================= Le pas conserve l'invariant ================= *)
Lemma inv_empty : Inv empty.
Proof. constructor; cbn; try constructor; intros; contradiction. Qed.

Lemma ss_head R x l : StronglySorted (rp R) (x :: l) -> Forall (rp R x) l.
Proof. intros H. inversion H; assumption. Qed.

Lemma step_inv b e : Inv b -> Inv (rbook (step b e)).
Proof.
  intros HI. destruct HI as [Hsb Hsa Hpb Hpa Hnb Hna Hdj Hnc].
  destruct e as [[|] i p q|[|] i q|i]; unfold step.
  - (* Limit Buy *)
    destruct (Nat.eqb q 0 || liveb b i) eqn:E.
    + constructor; assumption.
    + apply orb_false_iff in E as [Eq El]. apply liveb_false in El as [Ln La]. apply Nat.eqb_neq in Eq.
      destruct (match_facts Rask (fun a => Nat.leb a p) i (asks b) q Hsa Hpa Hna) as (Fs & Fp & Fn & Fi & Fy).
      destruct (match_cross (fun a => Nat.leb a p) i (asks b) q) as [_ Hcr].
      cbn zeta. set (r := match_ (fun a => Nat.leb a p) i q (asks b)) in *.
      destruct (Nat.eqb_spec (mq r) 0) as [Hq0|Hq0]; cbn.
      * constructor; cbn; try assumption.
        -- intros j Hj. intros Hj2. apply (Hdj j Hj). apply Fi. exact Hj2.
        -- intros x y Hx Hy. destruct (Fy y Hy) as [y0 [H1 H2]]. rewrite H2. apply Hnc; assumption.
      * assert (Hnew : forall y, In y (mopp r) -> p < oprice y).
        { destruct Hcr as [H|[H|[m [rest' [H1 H2]]]]]; [lia| |].
          - intros y Hy. rewrite H in Hy. contradiction.
          - intros y Hy. rewrite H1 in Hy. apply Nat.leb_gt in H2.
            destruct Hy as [<-|Hy]; [exact H2|].
            rewrite H1 in Fs. apply ss_head in Fs. rewrite Forall_forall in Fs. specialize (Fs y Hy). unfold rp, Rask in Fs.
            apply Nat.leb_le in Fs. lia. }
        constructor; cbn.
        -- apply insert_sorted; [exact Rbid_trans|exact Rbid_total|exact Hsb].
        -- exact Fs.
        -- apply insert_pos; [unfold pos; cbn; lia|exact Hpb].
        -- exact Fp.
        -- apply insert_nodup; assumption.
        -- exact Fn.
        -- intros j Hj. apply insert_ids_in in Hj as [->|Hj]; cbn.
           ++ intros Hj2. apply Fi in Hj2. contradiction.
           ++ intros Hj2. apply (Hdj j Hj). apply Fi. exact Hj2.
        -- intros x y Hx Hy. apply insert_in in Hx as [<-|Hx]; cbn; [apply Hnew; exact Hy|].
           destruct (Fy y Hy) as [y0 [H1 H2]]. rewrite H2. apply Hnc; assumption.
  - (* Limit Sell *)
    destruct (Nat.eqb q 0 || liveb b i) eqn:E.
    + constructor; assumption.
    + apply orb_false_iff in E as [Eq El]. apply liveb_false in El as [Ln La]. apply Nat.eqb_neq in Eq.
      destruct (match_facts Rbid (fun a => Nat.leb p a) i (bids b) q Hsb Hpb Hnb) as (Fs & Fp & Fn & Fi & Fy).
      destruct (match_cross (fun a => Nat.leb p a) i (bids b) q) as [_ Hcr].
      cbn zeta. set (r := match_ (fun a => Nat.leb p a) i q (bids b)) in *.
      destruct (Nat.eqb_spec (mq r) 0) as [Hq0|Hq0]; cbn.
      * constructor; cbn; try assumption.
        -- intros j Hj. intros Hj2. apply (Hdj j); [apply Fi; exact Hj|exact Hj2].
        -- intros x y Hx Hy. destruct (Fy x Hx) as [x0 [H1 H2]]. rewrite H2. apply Hnc; assumption.
      * assert (Hnew : forall x, In x (mopp r) -> oprice x < p).
        { destruct Hcr as [H|[H|[m [rest' [H1 H2]]]]]; [lia| |].
          - intros x Hx. rewrite H in Hx. contradiction.
          - intros x Hx. rewrite H1 in Hx. apply Nat.leb_gt in H2.
            destruct Hx as [<-|Hx]; [exact H2|].
            rewrite H1 in Fs. apply ss_head in Fs. rewrite Forall_forall in Fs. specialize (Fs x Hx). unfold rp, Rbid in Fs.
            apply Nat.leb_le in Fs. lia. }
        constructor; cbn.
        -- exact Fs.
        -- apply insert_sorted; [exact Rask_trans|exact Rask_total|exact Hsa].
        -- exact Fp.
        -- apply insert_pos; [unfold pos; cbn; lia|exact Hpa].
        -- exact Fn.
        -- apply insert_nodup; assumption.
        -- intros j Hj. intros Hj2. apply insert_ids_in in Hj2 as [->|Hj2].
           ++ apply Fi in Hj. contradiction.
           ++ apply (Hdj j); [apply Fi; exact Hj|exact Hj2].
        -- intros x y Hx Hy. apply insert_in in Hy as [<-|Hy]; cbn; [apply Hnew; exact Hx|].
           destruct (Fy x Hx) as [x0 [H1 H2]]. rewrite H2. apply Hnc; assumption.
  - (* Market Buy *)
    destruct (match_facts Rask (fun _ => true) i (asks b) q Hsa Hpa Hna) as (Fs & Fp & Fn & Fi & Fy).
    cbn zeta. constructor; cbn; try assumption.
    + intros j Hj Hj2. apply (Hdj j Hj). apply Fi. exact Hj2.
    + intros x y Hx Hy. destruct (Fy y Hy) as [y0 [H1 H2]]. rewrite H2. apply Hnc; assumption.
  - (* Market Sell *)
    destruct (match_facts Rbid (fun _ => true) i (bids b) q Hsb Hpb Hnb) as (Fs & Fp & Fn & Fi & Fy).
    cbn zeta. constructor; cbn; try assumption.
    + intros j Hj Hj2. apply (Hdj j); [apply Fi; exact Hj|exact Hj2].
    + intros x y Hx Hy. destruct (Fy x Hx) as [x0 [H1 H2]]. rewrite H2. apply Hnc; assumption.
  - (* Cancel *)
    constructor; cbn.
    + apply rm_sorted; exact Hsb.
    + apply rm_sorted; exact Hsa.
    + apply rm_pos; exact Hpb.
    + apply rm_pos; exact Hpa.
    + apply rm_nodup; exact Hnb.
    + apply rm_nodup; exact Hna.
    + intros j Hj Hj2. apply (Hdj j).
      * unfold ids in *. apply in_map_iff in Hj as [x [Hx Hx']]. apply in_map_iff. exists x. split; [exact Hx|eapply rm_sub; eauto].
      * unfold ids in *. apply in_map_iff in Hj2 as [x [Hx Hx']]. apply in_map_iff. exists x. split; [exact Hx|eapply rm_sub; eauto].
    + intros x y Hx Hy. apply Hnc; eapply rm_sub; eauto.
Qed.

Theorem run_inv b es : Inv b -> Inv (fst (run b es)).
Proof.
  revert b. induction es as [|e t IH]; intros b HI; cbn; [exact HI|].
  destruct (run (rbook (step b e)) t) as [b' ts] eqn:E. cbn.
  pose proof (IH (rbook (step b e)) (step_inv b e HI)) as H. rewrite E in H. exact H.
Qed.

Corollary reachable_inv es : Inv (fst (run empty es)).
Proof. apply run_inv. exact inv_empty. Qed.

(* ================= Conservation des quantités ================= *)
Definition event_qty (e : event) : nat :=
  match e with Limit _ _ _ q => q | Market _ _ q => q | Cancel _ => 0 end.

Definition is_cancel (e : event) : bool := match e with Cancel _ => true | _ => false end.

(* Pour un ordre limit ou market : la quantité entrante se répartit en échangé + posé + abandonné ;
   le total du carnet varie de (posé - échangé). *)
Theorem step_conserve_order b e : is_cancel e = false ->
  sumt (rtrades (step b e)) + rrested (step b e) + rdropped (step b e) = event_qty e /\
  total (rbook (step b e)) + sumt (rtrades (step b e)) = total b + rrested (step b e).
Proof.
  destruct e as [[|] i p q|[|] i q|i]; intros Hc; try discriminate; unfold step, total.
  - destruct (Nat.eqb q 0 || liveb b i); cbn; [lia|].
    destruct (match_conserve (fun a => Nat.leb a p) i (asks b) q) as [H1 H2]. cbn zeta.
    destruct (Nat.eqb_spec (mq (match_ (fun a => Nat.leb a p) i q (asks b))) 0); cbn;
      [|rewrite insert_sumq; cbn]; lia.
  - destruct (Nat.eqb q 0 || liveb b i); cbn; [lia|].
    destruct (match_conserve (fun a => Nat.leb p a) i (bids b) q) as [H1 H2]. cbn zeta.
    destruct (Nat.eqb_spec (mq (match_ (fun a => Nat.leb p a) i q (bids b))) 0); cbn;
      [|rewrite insert_sumq; cbn]; lia.
  - destruct (match_conserve (fun _ => true) i (asks b) q) as [H1 H2]. cbn. lia.
  - destruct (match_conserve (fun _ => true) i (bids b) q) as [H1 H2]. cbn. lia.
Qed.

Theorem step_conserve_cancel b i :
  rtrades (step b (Cancel i)) = [] /\ rrested (step b (Cancel i)) = 0 /\
  total (rbook (step b (Cancel i))) + rdropped (step b (Cancel i)) = total b.
Proof.
  unfold step, total; cbn. split; [reflexivity|split; [reflexivity|]].
  rewrite (rm_sum i (bids b)), (rm_sum i (asks b)). lia.
Qed.

(* Annulation : l'ordre n'est plus dans le carnet. *)
Theorem cancel_removes b i : Inv b ->
  ~ In i (ids (bids (rbook (step b (Cancel i))))) /\ ~ In i (ids (asks (rbook (step b (Cancel i))))).
Proof.
  intros HI. cbn. split; [apply rm_gone; exact (inv_nb _ HI)|apply rm_gone; exact (inv_na _ HI)].
Qed.

(* ================= Priorité prix-temps ================= *)
(* Côté consommé par l'événement. *)
Definition maker_side (b : book) (e : event) : list ord :=
  match e with
  | Limit Buy _ _ _ | Market Buy _ _ => asks b
  | Limit Sell _ _ _ | Market Sell _ _ => bids b
  | Cancel _ => []
  end.

(* Le preneur consomme le côté opposé dans l'ordre exact du carnet (prix, puis arrivée) : les teneurs des échanges forment un préfixe
   de la liste des identifiants ; les échanges ont une quantité > 0. *)
Theorem step_fifo b e : Inv b ->
  map tm (rtrades (step b e)) = firstn (length (rtrades (step b e))) (ids (maker_side b e)) /\
  Forall (fun t => 0 < tq t) (rtrades (step b e)).
Proof.
  intros HI.
  destruct e as [[|] i p q|[|] i q|i]; unfold step; cbn.
  - destruct (Nat.eqb q 0 || liveb b i); cbn; [auto|].
    destruct (match_ids (fun a => Nat.leb a p) i (asks b) q) as [k [_ [H _]]].
    destruct (match_pos (fun a => Nat.leb a p) i (asks b) q (inv_pa _ HI)) as [_ H2]. auto.
  - destruct (Nat.eqb q 0 || liveb b i); cbn; [auto|].
    destruct (match_ids (fun a => Nat.leb p a) i (bids b) q) as [k [_ [H _]]].
    destruct (match_pos (fun a => Nat.leb p a) i (bids b) q (inv_pb _ HI)) as [_ H2]. auto.
  - destruct (match_ids (fun _ => true) i (asks b) q) as [k [_ [H _]]].
    destruct (match_pos (fun _ => true) i (asks b) q (inv_pa _ HI)) as [_ H2]. auto.
  - destruct (match_ids (fun _ => true) i (bids b) q) as [k [_ [H _]]].
    destruct (match_pos (fun _ => true) i (bids b) q (inv_pb _ HI)) as [_ H2]. auto.
  - auto.
Qed.

(* Prix : achat = prix croissants des teneurs, jamais au-dessus de la limite du preneur ; vente symétrique. *)
Definition price_priority (e : event) (ts : list trade) : Prop :=
  match e with
  | Limit Buy _ p _ => StronglySorted (fun a c => tp a <= tp c) ts /\ Forall (fun t => tp t <= p) ts
  | Limit Sell _ p _ => StronglySorted (fun a c => tp c <= tp a) ts /\ Forall (fun t => p <= tp t) ts
  | Market Buy _ _ => StronglySorted (fun a c => tp a <= tp c) ts
  | Market Sell _ _ => StronglySorted (fun a c => tp c <= tp a) ts
  | Cancel _ => ts = []
  end.

Lemma ss_impl {A} (P Q : A -> A -> Prop) l : (forall a c, P a c -> Q a c) -> StronglySorted P l -> StronglySorted Q l.
Proof.
  intros H Hs. induction Hs as [|x l' Hs IH Hf]; constructor; [assumption|]. eapply Forall_impl; [|exact Hf]. cbn. intros; apply H; assumption.
Qed.

Theorem step_price_priority b e : Inv b -> price_priority e (rtrades (step b e)).
Proof.
  intros HI.
  destruct e as [[|] i p q|[|] i q|i]; unfold step, price_priority; cbn.
  - destruct (Nat.eqb q 0 || liveb b i); cbn; [split; constructor|].
    split.
    + eapply ss_impl; [|apply (match_trades_sorted Rask (fun a => Nat.leb a p) i (asks b) q (inv_sa _ HI))].
      intros a c H. unfold Rask in H. apply Nat.leb_le in H. exact H.
    + destruct (match_cross (fun a => Nat.leb a p) i (asks b) q) as [H _].
      eapply Forall_impl; [|exact H]. cbn. intros t Ht. apply Nat.leb_le in Ht. exact Ht.
  - destruct (Nat.eqb q 0 || liveb b i); cbn; [split; constructor|].
    split.
    + eapply ss_impl; [|apply (match_trades_sorted Rbid (fun a => Nat.leb p a) i (bids b) q (inv_sb _ HI))].
      intros a c H. unfold Rbid in H. apply Nat.leb_le in H. exact H.
    + destruct (match_cross (fun a => Nat.leb p a) i (bids b) q) as [H _].
      eapply Forall_impl; [|exact H]. cbn. intros t Ht. apply Nat.leb_le in Ht. exact Ht.
  - eapply ss_impl; [|apply (match_trades_sorted Rask (fun _ => true) i (asks b) q (inv_sa _ HI))].
    intros a c H. unfold Rask in H. apply Nat.leb_le in H. exact H.
  - eapply ss_impl; [|apply (match_trades_sorted Rbid (fun _ => true) i (bids b) q (inv_sb _ HI))].
    intros a c H. unfold Rbid in H. apply Nat.leb_le in H. exact H.
  - reflexivity.
Qed.

(* Priorité temps à l'entrée : le reliquat d'un limit se place derrière tous les ordres de son prix et de meilleur prix. *)
Theorem rest_time_priority_buy o l : sorted Rbid l -> exists l1 l2,
  l = l1 ++ l2 /\ insert Rbid o l = l1 ++ o :: l2 /\
  Forall (fun h => oprice o <= oprice h) l1 /\ Forall (fun h => oprice h < oprice o) l2.
Proof.
  intros Hs. destruct (insert_time_priority Rbid Rbid_trans o l Hs) as [l1 [l2 [H1 [H2 [H3 H4]]]]].
  exists l1, l2. repeat split; auto.
  - eapply Forall_impl; [|exact H3]. cbn. intros h Hh. unfold Rbid in Hh. apply Nat.leb_le in Hh. exact Hh.
  - eapply Forall_impl; [|exact H4]. cbn. intros h Hh. unfold Rbid in Hh. apply Nat.leb_gt in Hh. exact Hh.
Qed.

Theorem rest_time_priority_sell o l : sorted Rask l -> exists l1 l2,
  l = l1 ++ l2 /\ insert Rask o l = l1 ++ o :: l2 /\
  Forall (fun h => oprice h <= oprice o) l1 /\ Forall (fun h => oprice o < oprice h) l2.
Proof.
  intros Hs. destruct (insert_time_priority Rask Rask_trans o l Hs) as [l1 [l2 [H1 [H2 [H3 H4]]]]].
  exists l1, l2. repeat split; auto.
  - eapply Forall_impl; [|exact H3]. cbn. intros h Hh. unfold Rask in Hh. apply Nat.leb_le in Hh. exact Hh.
  - eapply Forall_impl; [|exact H4]. cbn. intros h Hh. unfold Rask in Hh. apply Nat.leb_gt in Hh. exact Hh.
Qed.

Print Assumptions step_inv.
Print Assumptions run_inv.
Print Assumptions step_conserve_order.
Print Assumptions step_conserve_cancel.
Print Assumptions cancel_removes.
Print Assumptions step_fifo.
Print Assumptions step_price_priority.
Print Assumptions rest_time_priority_buy.
Print Assumptions rest_time_priority_sell.
