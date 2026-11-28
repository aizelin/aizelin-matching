(** Invariants et boucle d'insertion. *)
From Stdlib Require Import List ZArith Lia Arith.
Import ListNotations.
From AizelinMatching Require Import Matching MatchingImpl InsertImpl MemOrd.
Local Open Scope Z_scope.

Definition iinv (n : nat) (s : ist) : Prop := Forall ord_ok (ipr s) /\ (length (ipr s) <= n)%nat.

Lemma iinv_step n R o s : iinv n s -> iinv n (istep R o s).
Proof.
  intros [H1 H2]. unfold istep. destruct (idone s); [split; assumption|].
  destruct (ipr s) as [|h t] eqn:E; [unfold iinv; cbn; split; [constructor|lia]|].
  destruct (R (oprice h) (oprice o)); unfold iinv; cbn.
  - inversion H1; subst. cbn in H2. split; [assumption|lia].
  - split; assumption.
Qed.

Lemma iinv_iiter n N R o s : iinv n s -> iinv n (iiter N R o s).
Proof. revert s. induction N as [|N IH]; intros s H; [exact H|]. cbn [iiter]. apply IH. apply iinv_step. exact H. Qed.

Lemma flat_o_rev_insert R o l S Pr :
  insert R o l = (rev S ++ o :: Pr)%list ->
  flat_o (rev (insert R o l)) = (flat_o (rev Pr) ++ (enc_o o ++ flat_o S))%list.
Proof.
  intros H. rewrite H, rev_app_distr, rev_involutive. cbn [rev].
  rewrite !flat_o_app. change (flat_o [o]) with (enc_o o ++ []). rewrite app_nil_r, <- app_assoc. reflexivity.
Qed.
