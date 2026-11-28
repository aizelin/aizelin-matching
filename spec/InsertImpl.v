(* Modèle d'état de l'insertion (celle du code bedrock2) : le trou parcourt le tableau depuis le meilleur ordre ;
   [ipr] = ordres encore devant le trou (dans l'ordre de la spécification), [isf] = ordres déjà décalés. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinMatching Require Import Matching.

Record ist := mkist { ipr : list ord; isf : list ord; idone : bool }.

Definition istep (R : nat -> nat -> bool) (o : ord) (s : ist) : ist :=
  if idone s then s
  else match ipr s with
       | [] => mkist [] (isf s) true
       | h :: t => if R (oprice h) (oprice o) then mkist t (h :: isf s) false else mkist (ipr s) (isf s) true
       end.

Fixpoint iiter (N : nat) R o (s : ist) : ist :=
  match N with 0 => s | S n => iiter n R o (istep R o s) end.

(* Invariant : insert R o l = rev S ++ insert R o Pr. *)
Lemma istep_pres R o s l : insert R o l = (rev (isf s) ++ insert R o (ipr s))%list ->
  insert R o l = (rev (isf (istep R o s)) ++ insert R o (ipr (istep R o s)))%list.
Proof.
  intros H. unfold istep. destruct (idone s); [exact H|].
  destruct (ipr s) as [|h t]; [exact H|].
  destruct (R (oprice h) (oprice o)) eqn:E; [|exact H].
  cbn [ipr isf]. rewrite H. cbn [insert]. rewrite E. cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma iiter_pres N R o s l : insert R o l = (rev (isf s) ++ insert R o (ipr s))%list ->
  insert R o l = (rev (isf (iiter N R o s)) ++ insert R o (ipr (iiter N R o s)))%list.
Proof. revert s. induction N as [|N IH]; intros s H; [exact H|]. cbn [iiter]. apply IH. apply istep_pres. exact H. Qed.

Definition stopped R o (s : ist) : Prop :=
  ipr s = [] \/ exists h t, ipr s = h :: t /\ R (oprice h) (oprice o) = false.

Definition qinv R o (s : ist) : Prop := idone s = true -> stopped R o s.

Lemma stopped_istep R o s : stopped R o s -> stopped R o (istep R o s).
Proof.
  intros H. unfold istep. destruct (idone s) eqn:Hd; [exact H|].
  destruct H as [H|(h & t & H & E)].
  - rewrite H. left. reflexivity.
  - rewrite H, E. right. exists h, t. auto.
Qed.

Lemma stopped_iiter N R o s : stopped R o s -> stopped R o (iiter N R o s).
Proof. revert s. induction N as [|N IH]; intros s H; [exact H|]. cbn [iiter]. apply IH. apply stopped_istep. exact H. Qed.

Lemma qinv_istep R o s : qinv R o s -> qinv R o (istep R o s).
Proof.
  intros H Hd. unfold istep in *. destruct (idone s) eqn:E.
  - apply H. exact Hd.
  - destruct (ipr s) as [|h t] eqn:Ep; cbn in *.
    + left. reflexivity.
    + destruct (R (oprice h) (oprice o)) eqn:Er; cbn in *; [discriminate|]. right. exists h, t. auto.
Qed.

Lemma qinv_iiter N R o s : qinv R o s -> qinv R o (iiter N R o s).
Proof. revert s. induction N as [|N IH]; intros s H; [exact H|]. cbn [iiter]. apply IH. apply qinv_istep. exact H. Qed.

Lemma iiter_stopped : forall N R o s, qinv R o s -> (length (ipr s) <= N)%nat -> stopped R o (iiter N R o s).
Proof.
  induction N as [|N IH]; intros R o s Hq HN.
  - destruct (ipr s) eqn:E; [left; cbn; exact E|cbn in HN; lia].
  - cbn [iiter]. destruct (idone s) eqn:Hd.
    + apply stopped_iiter. apply stopped_istep. apply Hq. exact Hd.
    + unfold istep at 1. rewrite Hd. destruct (ipr s) as [|h t] eqn:E.
      * apply IH; [|cbn; lia]. intros _. left. reflexivity.
      * destruct (R (oprice h) (oprice o)) eqn:Hr.
        -- apply IH; [intros H; discriminate|]. cbn. cbn in HN |- *; try rewrite E in HN; cbn in HN; lia.
        -- apply stopped_iiter. right. cbn. exists h, t. auto.
Qed.

(* Résultat : après N >= |l| pas depuis ([l], [], faux), insert R o l = rev S ++ o :: Pr. *)
Theorem iiter_insert N R o l : (length l <= N)%nat ->
  insert R o l = (rev (isf (iiter N R o (mkist l [] false))) ++ o :: ipr (iiter N R o (mkist l [] false)))%list.
Proof.
  intros HN.
  pose proof (iiter_pres N R o (mkist l [] false) l eq_refl) as H.
  assert (Hq : qinv R o (mkist l [] false)) by (intros Hd; discriminate).
  pose proof (iiter_stopped N R o _ Hq HN) as Hs.
  rewrite H. f_equal. destruct Hs as [Hs|(h & t & Hs & E)]; rewrite Hs.
  - reflexivity.
  - cbn [insert]. rewrite E. reflexivity.
Qed.
Print Assumptions iiter_insert.

Lemma iiter_S_r N R o s : iiter (S N) R o s = istep R o (iiter N R o s).
Proof. revert s. induction N as [|N IH]; intros s; [reflexivity|]. cbn [iiter]. apply IH. Qed.

Lemma istep_ipr_suffix R o s : exists h, ipr (istep R o s) = ipr s \/ ipr s = h :: ipr (istep R o s).
Proof.
  unfold istep. destruct (idone s); [exists o; left; reflexivity|].
  destruct (ipr s) as [|h t]; [exists o; left; reflexivity|].
  destruct (R (oprice h) (oprice o)); [exists h; right; reflexivity|exists o; left; reflexivity].
Qed.
