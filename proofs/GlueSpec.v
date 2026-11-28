(** Lien entre les fonctions pures du collage ([limr], match_, rm) et [Matching.step]. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinMatching Require Import Matching MatchingImpl CancelImpl HasId MemOrd.

Local Open Scope list_scope.

Definition limr (isb : bool) (L O : list ord) (i p q : nat) : list ord * list ord * list trade * nat * nat :=
  if (Nat.eqb q 0 || hasf i L || hasf i O)%bool then (L, O, [], 0%nat, q)
  else let r := match_ (cross_of isb p) i q O in
       ((if Nat.eqb (mq r) 0 then L else insert (Rof isb) (mkord i p (mq r)) L), mopp r, mts r, mq r, 0%nat).

Lemma existsb_ids i l : existsb (Nat.eqb i) (ids l) = hasf i l.
Proof.
  unfold ids, hasf. induction l as [|h t IH]; cbn; [reflexivity|]. rewrite IH. f_equal. apply Nat.eqb_sym.
Qed.

Lemma liveb_hasf b i : liveb b i = (hasf i (bids b) || hasf i (asks b))%bool.
Proof. unfold liveb. rewrite !existsb_ids. reflexivity. Qed.

Lemma step_limit_buy b i p q :
  step b (Limit Buy i p q) =
  let '(L', O', ts, rest, drop) := limr true (bids b) (asks b) i p q in mkresult (mkbook L' O') ts rest drop.
Proof.
  destruct b as [B A]. unfold step, limr. rewrite liveb_hasf. cbn [bids asks].
  destruct (Nat.eqb q 0) eqn:E0; cbn [orb]; [reflexivity|].
  destruct (hasf i B), (hasf i A); cbn [orb]; try reflexivity.
  all: try (cbn [cross_of Rof]; reflexivity).
Qed.

Lemma step_limit_sell b i p q :
  step b (Limit Sell i p q) =
  let '(L', O', ts, rest, drop) := limr false (asks b) (bids b) i p q in mkresult (mkbook O' L') ts rest drop.
Proof.
  destruct b as [B A]. unfold step, limr. rewrite liveb_hasf. cbn [bids asks].
  destruct (Nat.eqb q 0) eqn:E0; cbn [orb]; [reflexivity|].
  destruct (hasf i B), (hasf i A); cbn [orb]; try reflexivity.
  all: try (cbn [cross_of Rof]; reflexivity).
Qed.

Definition ev_kind (e : event) : nat := match e with Limit _ _ _ _ => 0%nat | Market _ _ _ => 1%nat | Cancel _ => 2%nat end.
Definition ev_buy (e : event) : bool := match e with Limit Buy _ _ _ | Market Buy _ _ => true | _ => false end.
Definition ev_id (e : event) : nat := match e with Limit _ i _ _ => i | Market _ i _ => i | Cancel i => i end.
Definition ev_price (e : event) : nat := match e with Limit _ _ p _ => p | _ => 0%nat end.
Definition ev_qty (e : event) : nat := match e with Limit _ _ _ q => q | Market _ _ q => q | Cancel _ => 0%nat end.
Definition room (b : book) (capn : nat) (e : event) : Prop :=
  match e with
  | Limit Buy _ _ _ => (length (bids b) < capn)%nat
  | Limit Sell _ _ _ => (length (asks b) < capn)%nat
  | _ => True
  end.

Lemma step_market_buy b i q :
  step b (Market Buy i q) = mkresult (mkbook (bids b) (mopp (match_ (fun _ => true) i q (asks b)))) (mts (match_ (fun _ => true) i q (asks b))) 0 (mq (match_ (fun _ => true) i q (asks b))).
Proof. reflexivity. Qed.
Lemma step_market_sell b i q :
  step b (Market Sell i q) = mkresult (mkbook (mopp (match_ (fun _ => true) i q (bids b))) (asks b)) (mts (match_ (fun _ => true) i q (bids b))) 0 (mq (match_ (fun _ => true) i q (bids b))).
Proof. reflexivity. Qed.
Lemma step_cancel b i :
  step b (Cancel i) = mkresult (mkbook (rm i (bids b)) (rm i (asks b))) [] 0 (rmq i (bids b) + rmq i (asks b)).
Proof. reflexivity. Qed.
