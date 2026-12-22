(* Carnet à capacité fixe : la spécification de ce que fait l'implantation quand un côté est plein.
   [step_cap C] refuse (sans effet, quantité abandonnée) un ordre limit dont le côté de pose compte déjà [C] ordres,
   et vaut [step] sinon.  Aucun axiome. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinMatching Require Import Matching.

(* Le côté de pose est plein : le test porte sur le côté, avant tout appariement. *)
Definition full (C : nat) (b : book) (e : event) : bool :=
  match e with
  | Limit Buy _ _ _ => Nat.leb C (length (bids b))
  | Limit Sell _ _ _ => Nat.leb C (length (asks b))
  | _ => false
  end.

Definition step_cap (C : nat) (b : book) (e : event) : result :=
  if full C b e then mkresult b [] 0 (event_qty e) else step b e.

(* Statut rendu par l'implantation : 2 = côté plein, 0 = traité. *)
Definition status_cap (C : nat) (b : book) (e : event) : nat := if full C b e then 2 else 0.

Fixpoint run_cap (C : nat) (b : book) (es : list event) : book * list trade :=
  match es with
  | [] => (b, [])
  | e :: t => let r := step_cap C b e in
              let '(b', ts) := run_cap C (rbook r) t in (b', rtrades r ++ ts)
  end.

Definition fits (C : nat) (b : book) : Prop := length (bids b) <= C /\ length (asks b) <= C.

(* ---------- Invariant et conservation ---------- *)
Theorem step_cap_inv C b e : Inv b -> Inv (rbook (step_cap C b e)).
Proof. intros H. unfold step_cap. destruct (full C b e); [exact H|apply step_inv; exact H]. Qed.

Theorem run_cap_inv C es : forall b, Inv b -> Inv (fst (run_cap C b es)).
Proof.
  induction es as [|e t IH]; intros b H; cbn [run_cap]; [exact H|].
  pose proof (IH (rbook (step_cap C b e)) (step_cap_inv C b e H)) as H'.
  destruct (run_cap C (rbook (step_cap C b e)) t) as [b' ts]. exact H'.
Qed.

Theorem step_cap_conserve_order C b e : is_cancel e = false ->
  sumt (rtrades (step_cap C b e)) + rrested (step_cap C b e) + rdropped (step_cap C b e) = event_qty e /\
  total (rbook (step_cap C b e)) + sumt (rtrades (step_cap C b e)) = total b + rrested (step_cap C b e).
Proof.
  intros H. unfold step_cap. destruct (full C b e); [cbn; lia|apply step_conserve_order; exact H].
Qed.

(* ---------- La capacité est respectée ---------- *)
Lemma match_length cross tk : forall opp q, length (mopp (match_ cross tk q opp)) <= length opp.
Proof.
  induction opp as [|m rest IH]; intros q; cbn; [lia|].
  destruct (Nat.eqb q 0); cbn; [lia|].
  destruct (cross (oprice m)); cbn; [|lia].
  destruct (Nat.ltb q (oqty m)); cbn; [lia|].
  specialize (IH (q - oqty m)). lia.
Qed.

Lemma insert_length R o l : length (insert R o l) = S (length l).
Proof. induction l as [|h t IH]; cbn; [reflexivity|]. destruct (R (oprice h) (oprice o)); cbn; lia. Qed.

Lemma rm_length_le i l : length (rm i l) <= length l.
Proof. induction l as [|h t IH]; cbn; [lia|]. destruct (Nat.eqb (oid h) i); cbn; lia. Qed.

(* Un pas ajoute au plus un ordre par côté, et seulement du côté d'un ordre limit. *)
Lemma step_length b e :
  length (bids (rbook (step b e))) <= length (bids b) + (match e with Limit Buy _ _ _ => 1 | _ => 0 end) /\
  length (asks (rbook (step b e))) <= length (asks b) + (match e with Limit Sell _ _ _ => 1 | _ => 0 end).
Proof.
  destruct e as [[|] i p q|[|] i q|i]; unfold step.
  - destruct (Nat.eqb q 0 || liveb b i)%bool; cbn [rbook bids asks]; [lia|].
    pose proof (match_length (fun a => Nat.leb a p) i (asks b) q).
    destruct (Nat.eqb _ 0); [|rewrite insert_length]; lia.
  - destruct (Nat.eqb q 0 || liveb b i)%bool; cbn [rbook bids asks]; [lia|].
    pose proof (match_length (fun a => Nat.leb p a) i (bids b) q).
    destruct (Nat.eqb _ 0); [|rewrite insert_length]; lia.
  - cbn [rbook bids asks]. pose proof (match_length (fun _ => true) i (asks b) q). lia.
  - cbn [rbook bids asks]. pose proof (match_length (fun _ => true) i (bids b) q). lia.
  - cbn [rbook bids asks]. pose proof (rm_length_le i (bids b)). pose proof (rm_length_le i (asks b)). lia.
Qed.

Theorem step_cap_fits C b e : fits C b -> fits C (rbook (step_cap C b e)).
Proof.
  intros [Hb Ha]. unfold step_cap. destruct (full C b e) eqn:F; [split; assumption|].
  destruct (step_length b e) as [Lb La].
  destruct e as [[|] i p q|[|] i q|i]; cbn [full] in F; try apply Nat.leb_gt in F; split; lia.
Qed.

Theorem run_cap_fits C es : forall b, fits C b -> fits C (fst (run_cap C b es)).
Proof.
  induction es as [|e t IH]; intros b H; cbn [run_cap]; [exact H|].
  pose proof (IH (rbook (step_cap C b e)) (step_cap_fits C b e H)) as H'.
  destruct (run_cap C (rbook (step_cap C b e)) t) as [b' ts]. exact H'.
Qed.

(* Depuis le carnet vide : invariant et capacité, quelle que soit la suite d'événements. *)
Corollary reachable_cap C es : Inv (fst (run_cap C empty es)) /\ fits C (fst (run_cap C empty es)).
Proof. split; [apply run_cap_inv, inv_empty|apply run_cap_fits; split; cbn; lia]. Qed.

(* ---------- Accord avec la spécification non bornée ---------- *)
Lemma step_cap_room C b e : full C b e = false -> step_cap C b e = step b e.
Proof. intros H. unfold step_cap. rewrite H. reflexivity. Qed.

(* Si aucun événement ne trouve son côté plein le long de [run], les deux spécifications coïncident. *)
Theorem run_cap_run C es : forall b,
  (forall j, j < length es -> full C (fst (run b (firstn j es))) (nth j es (Cancel 0)) = false) ->
  run_cap C b es = run b es.
Proof.
  induction es as [|e t IH]; intros b H; [reflexivity|]. cbn [run_cap run].
  assert (H0 : full C b e = false) by (apply (H 0); cbn; lia).
  rewrite (step_cap_room C b e H0). rewrite IH; [reflexivity|].
  intros j Hj. specialize (H (S j)). cbn [firstn run nth length] in H.
  destruct (run (rbook (step b e)) (firstn j t)) as [b' ts]. apply H. lia.
Qed.

(* Condition suffisante sans exécuter la suite : la capacité couvre les ordres présents et un ordre par événement. *)
Theorem run_cap_large C es : forall b, length (bids b) + length es <= C -> length (asks b) + length es <= C ->
  run_cap C b es = run b es.
Proof.
  induction es as [|e t IH]; intros b Hb Ha; [reflexivity|]. cbn [run_cap run]. cbn [length] in Hb, Ha.
  assert (F : full C b e = false) by (destruct e as [[|] ? ? ?|[|] ? ?|?]; cbn [full]; try reflexivity; apply Nat.leb_gt; lia).
  rewrite (step_cap_room C b e F). destruct (step_length b e) as [Lb La].
  rewrite IH; [reflexivity| |].
  - destruct e as [[|] ? ? ?|[|] ? ?|?]; lia.
  - destruct e as [[|] ? ? ?|[|] ? ?|?]; lia.
Qed.

Print Assumptions step_cap_inv.
Print Assumptions run_cap_inv.
Print Assumptions step_cap_conserve_order.
Print Assumptions step_cap_fits.
Print Assumptions reachable_cap.
Print Assumptions run_cap_run.
Print Assumptions run_cap_large.
