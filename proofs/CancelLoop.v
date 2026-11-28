(** Invariants de la boucle d'annulation. *)
From Stdlib Require Import List ZArith Lia Arith.
Import ListNotations.
From AizelinMatching Require Import Matching MatchingImpl CancelImpl MemOrd.
Local Open Scope Z_scope.

Definition cinv (n j : nat) (s : cst) : Prop :=
  (length (cd s) + b2n (cf s) = j)%nat /\ (length (cr s) + j = n)%nat /\ Forall ord_ok (cr s).

Lemma cinv_step n j i s : cinv n j s -> (j < n)%nat -> cinv n (S j) (cstep i s).
Proof.
  destruct s as [D R f q]. unfold cinv, cstep. cbn [cd cr cf cq]. intros (H1 & H2 & H3) Hj.
  destruct R as [|a r]; [cbn in H2; lia|]. inversion H3; subst. cbn [length] in *.
  destruct f; cbn [b2n] in *.
  - cbn [cd cr cf]. rewrite length_app. cbn [length b2n]. repeat split; [lia|lia|assumption].
  - destruct (Nat.eqb (oid a) i); cbn [cd cr cf]; [|rewrite length_app]; cbn [length b2n]; repeat split; try assumption; lia.
Qed.

Lemma cinv_citer n i s : cinv n 0 s -> forall j, (j <= n)%nat -> cinv n j (citer j i s).
Proof.
  intros H0 j. induction j as [|j IH]; intros Hj; [exact H0|].
  rewrite citer_S_r. apply cinv_step; [apply IH; lia|lia].
Qed.
