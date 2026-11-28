(** Invariants de la boucle d'appariement : [mstep] conserve les bornes et la forme de l'état. *)
From Stdlib Require Import List ZArith Lia Arith.
Import ListNotations.
From AizelinMatching Require Import Matching MatchingImpl MemOrd.
Local Open Scope Z_scope.

Definition linv (n : nat) (s : mst) : Prop :=
  (length (scur s) + spops s = n)%nat /\ Forall ord_ok (scur s) /\ Z.of_nat (sq s) < 2 ^ 32 /\
  (length (sacc s) = spops s \/ sq s = 0%nat).

Lemma linv_step n cross tk s : linv n s -> linv n (mstep cross tk s).
Proof.
  destruct s as [q cur acc dn pp]. intros (H1 & H2 & H3 & H4). cbn in *. change (2 ^ 32)%Z with 4294967296%Z in *.
  destruct dn.
  - rewrite mstep_done by reflexivity. repeat split; assumption.
  - destruct (Nat.eqb_spec q 0) as [->|Hq].
    + rewrite mstep_q0 by reflexivity. repeat split; assumption.
    + destruct cur as [|m rest].
      * rewrite mstep_nil by reflexivity. repeat split; assumption.
      * destruct (cross (oprice m)) eqn:Hc.
        -- destruct (Nat.ltb_spec q (oqty m)) as [Hlt|Hge].
           ++ rewrite (mstep_partial cross tk q m rest acc pp Hq Hc Hlt). cbn.
              inversion H2 as [|? ? (Ha & Hb & Hd) Hr]; subst. repeat split; try assumption; try lia.
              ** constructor; [|assumption]. cbn. unfold ord_ok in *. change (2 ^ 32)%Z with 4294967296%Z in *. cbn [oid oprice oqty]. repeat split; try assumption; lia. 
              ** right. reflexivity.
           ++ rewrite (mstep_full cross tk q m rest acc pp Hq Hc Hge). cbn.
              inversion H2 as [|? ? (Ha & Hb & Hd) Hr]; subst.
              change (2 ^ 32)%Z with 4294967296%Z in *. repeat split; try assumption; cbn in *; try lia.
              left. rewrite length_app. cbn. destruct H4 as [H4|H4]; lia.
        -- rewrite (mstep_nocross cross tk q m rest acc pp Hq Hc). cbn. repeat split; assumption.
Qed.

Lemma linv_iter n cross tk s j : linv n s -> linv n (iter j cross tk s).
Proof. intros H. induction j as [|j IH]; [exact H|]. rewrite iter_S_r. apply linv_step. exact IH. Qed.

Lemma acc_len_iter cross tk s j : (length (sacc (iter j cross tk s)) <= length (sacc s) + j)%nat.
Proof.
  induction j as [|j IH]; [cbn; lia|]. rewrite iter_S_r.
  unfold mstep. destruct (iter j cross tk s) as [q cur acc dn pp]. cbn in *.
  destruct dn; [cbn; lia|]. destruct (Nat.eqb q 0); [cbn; lia|].
  destruct cur as [|m rest]; [cbn; lia|]. destruct (cross (oprice m)).
  - destruct (Nat.ltb q (oqty m)); cbn; rewrite length_app; cbn; lia.
  - cbn. lia.
Qed.
