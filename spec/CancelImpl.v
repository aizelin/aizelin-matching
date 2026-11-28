(* Modèle d'état de l'annulation (celle du code bedrock2) : passage de bas en haut du tableau ; après la case trouvée,
   chaque ordre est recopié une case plus bas.  Sous l'hypothèse d'identifiants distincts, le résultat est [rm]. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinMatching Require Import Matching.

Record cst := mkcst { cd : list ord; cr : list ord; cf : bool; cq : nat }.

Definition cstep (i : nat) (s : cst) : cst :=
  match cr s with
  | [] => s
  | a :: r => if cf s then mkcst (cd s ++ [a]) r true (cq s)
              else if Nat.eqb (oid a) i then mkcst (cd s) r true (oqty a)
              else mkcst (cd s ++ [a]) r false (cq s)
  end.

Fixpoint citer (N : nat) i (s : cst) : cst := match N with 0 => s | S n => citer n i (cstep i s) end.

Fixpoint rmfirst (i : nat) (A : list ord) : list ord :=
  match A with [] => [] | a :: r => if Nat.eqb (oid a) i then r else a :: rmfirst i r end.
Fixpoint qfirst (i : nat) (A : list ord) (q : nat) : nat :=
  match A with [] => q | a :: r => if Nat.eqb (oid a) i then oqty a else qfirst i r q end.

Lemma citer_gen i : forall N D A f q, (length A <= N)%nat ->
  exists f', citer N i (mkcst D A f q) =
    mkcst (D ++ (if f then A else rmfirst i A)) [] f' (if f then q else qfirst i A q).
Proof.
  induction N as [|N IH]; intros D A f q HN.
  - destruct A; [|cbn in HN; lia]. exists f. destruct f; cbn; rewrite app_nil_r; reflexivity.
  - destruct A as [|a r].
    + cbn [citer cstep cr]. destruct (IH D [] f q ltac:(cbn; lia)) as [f' H]. exists f'. exact H.
    + cbn [citer cstep cr cf cd cq]. destruct f.
      * destruct (IH (D ++ [a]) r true q ltac:(cbn in HN; lia)) as [f' H]. exists f'. rewrite H.
        rewrite <- app_assoc. reflexivity.
      * destruct (Nat.eqb (oid a) i) eqn:E.
        -- destruct (IH D r true (oqty a) ltac:(cbn in HN; lia)) as [f' H]. exists f'. rewrite H.
           cbn [rmfirst qfirst]. rewrite E. reflexivity.
        -- destruct (IH (D ++ [a]) r false q ltac:(cbn in HN; lia)) as [f' H]. exists f'. rewrite H.
           cbn [rmfirst qfirst]. rewrite E. rewrite <- app_assoc. reflexivity.
Qed.

Definition nop (i : nat) (o : ord) : bool := negb (Nat.eqb (oid o) i).
Fixpoint qsum (i : nat) (l : list ord) : nat :=
  match l with [] => 0 | h :: t => (if Nat.eqb (oid h) i then oqty h else 0) + qsum i t end.

Lemma filter_id {A} (p : A -> bool) l : (forall x, In x l -> p x = true) -> filter p l = l.
Proof. induction l as [|h t IH]; intros H; cbn; [reflexivity|]. rewrite (H h (or_introl eq_refl)). rewrite IH; [reflexivity|]. intros x Hx. apply H. right. exact Hx. Qed.

Lemma none_in i t : ~ In i (map oid t) -> forall x, In x t -> nop i x = true.
Proof. intros H x Hx. unfold nop. apply negb_true_iff. apply Nat.eqb_neq. intros E. apply H. rewrite <- E. apply in_map. exact Hx. Qed.

Lemma qsum_none i t : ~ In i (map oid t) -> qsum i t = 0.
Proof.
  induction t as [|h r IH]; intros H; [reflexivity|]. cbn in H |- *. 
  destruct (Nat.eqb_spec (oid h) i); [exfalso; apply H; left; assumption|]. rewrite IH by tauto. reflexivity.
Qed.

Lemma rm_filter i l : NoDup (map oid l) -> rm i l = filter (nop i) l.
Proof.
  induction l as [|h t IH]; intros Hd; cbn; [reflexivity|].
  inversion Hd; subst. unfold nop at 1. destruct (Nat.eqb_spec (oid h) i) as [E|E]; cbn.
  - symmetry. apply filter_id. apply none_in. rewrite <- E. exact H1.
  - rewrite IH by assumption. reflexivity.
Qed.

Lemma rmfirst_filter i A : NoDup (map oid A) -> rmfirst i A = filter (nop i) A.
Proof.
  induction A as [|h t IH]; intros Hd; cbn; [reflexivity|].
  inversion Hd; subst. unfold nop at 1. destruct (Nat.eqb_spec (oid h) i) as [E|E]; cbn.
  - symmetry. apply filter_id. apply none_in. rewrite <- E. exact H1.
  - rewrite IH by assumption. reflexivity.
Qed.

Lemma rmq_qsum i l : NoDup (map oid l) -> rmq i l = qsum i l.
Proof.
  induction l as [|h t IH]; intros Hd; cbn; [reflexivity|].
  inversion Hd; subst. destruct (Nat.eqb_spec (oid h) i) as [E|E].
  - rewrite qsum_none by (rewrite <- E; exact H1). lia.
  - rewrite IH by assumption. lia.
Qed.

Lemma qfirst_qsum i A : NoDup (map oid A) -> qfirst i A 0 = qsum i A.
Proof.
  induction A as [|h t IH]; intros Hd; cbn; [reflexivity|].
  inversion Hd; subst. destruct (Nat.eqb_spec (oid h) i) as [E|E].
  - rewrite qsum_none by (rewrite <- E; exact H1). lia.
  - rewrite IH by assumption. lia.
Qed.

Lemma qsum_rev i l : qsum i (rev l) = qsum i l.
Proof.
  induction l as [|h t IH]; cbn; [reflexivity|].
  assert (forall A B, qsum i (A ++ B) = qsum i A + qsum i B) as Hs.
  { induction A as [|a r IH2]; intros B; cbn; [reflexivity|]. rewrite IH2. lia. }
  rewrite Hs, IH. cbn. lia.
Qed.

Theorem cancel_model N i l : (length l <= N)%nat -> NoDup (map oid l) ->
  exists f, citer N i (mkcst [] (rev l) false 0) = mkcst (rev (rm i l)) [] f (rmq i l).
Proof.
  intros HN Hd.
  destruct (citer_gen i N [] (rev l) false 0 ltac:(rewrite length_rev; exact HN)) as [f H]. exists f. rewrite H. cbn [app].
  assert (Hr : NoDup (map oid (rev l))) by (rewrite map_rev; apply NoDup_rev; exact Hd).
  rewrite (rmfirst_filter i _ Hr), (rm_filter i _ Hd), filter_rev. rewrite (qfirst_qsum i _ Hr), (rmq_qsum i _ Hd), qsum_rev. reflexivity.
Qed.
Print Assumptions cancel_model.

Lemma citer_S_r N i s : citer (S N) i s = cstep i (citer N i s).
Proof. revert s. induction N as [|N IH]; intros s; [reflexivity|]. cbn [citer]. apply IH. Qed.
