(* Modèle d'état de la boucle d'appariement (celle du code bedrock2) : [mstep] consomme au plus un ordre au repos ;
   N pas avec N >= longueur de la file donnent exactement [match_].  Bibliothèque standard seule. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinMatching Require Import Matching.

Record mst := mkmst { sq : nat; scur : list ord; sacc : list trade; sdone : bool; spops : nat }.

Definition mstep (cross : nat -> bool) (tk : nat) (s : mst) : mst :=
  if sdone s then s
  else if Nat.eqb (sq s) 0 then s
  else match scur s with
       | [] => s
       | m :: rest =>
         if cross (oprice m) then
           if Nat.ltb (sq s) (oqty m) then
             mkmst 0 (mkord (oid m) (oprice m) (oqty m - sq s) :: rest)
                   (sacc s ++ [mktrade tk (oid m) (oprice m) (sq s)]) false (spops s)
           else
             mkmst (sq s - oqty m) rest (sacc s ++ [mktrade tk (oid m) (oprice m) (oqty m)]) false (S (spops s))
         else mkmst (sq s) (scur s) (sacc s) true (spops s)
       end.

Fixpoint iter (N : nat) (cross : nat -> bool) (tk : nat) (s : mst) : mst :=
  match N with 0 => s | S n => iter n cross tk (mstep cross tk s) end.

Arguments Nat.ltb : simpl never.
Arguments Nat.eqb : simpl never.

Lemma iter_fix N cross tk s : mstep cross tk s = s -> iter N cross tk s = s.
Proof. intros H. induction N as [|n IH]; cbn; [reflexivity|]. rewrite H. exact IH. Qed.

Lemma match_ids_len cross tk opp q : (length (mopp (match_ cross tk q opp)) <= length opp)%nat.
Proof.
  destruct (match_ids cross tk opp q) as [k [H _]].
  apply (f_equal (@length nat)) in H. unfold ids in H. rewrite !length_map, length_skipn in H. rewrite length_map in H. lia.
Qed.

Lemma mstep_nil cross tk s : scur s = [] -> mstep cross tk s = s.
Proof. intros H. unfold mstep. rewrite H. destruct (sdone s); [reflexivity|]. destruct (Nat.eqb (sq s) 0); reflexivity. Qed.

Lemma mstep_q0 cross tk s : sq s = 0 -> mstep cross tk s = s.
Proof. intros H. unfold mstep. destruct (sdone s); [reflexivity|]. rewrite H. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma mstep_done cross tk s : sdone s = true -> mstep cross tk s = s.
Proof. intros H. unfold mstep. rewrite H. reflexivity. Qed.

Section Eqs.
  Variables (cross : nat -> bool) (tk q : nat) (m : ord) (rest : list ord) (acc : list trade) (pops : nat).
  Hypothesis Hq : q <> 0.

  Lemma mstep_nocross : cross (oprice m) = false ->
    mstep cross tk (mkmst q (m :: rest) acc false pops) = mkmst q (m :: rest) acc true pops.
  Proof. intros H. unfold mstep. cbn. rewrite (proj2 (Nat.eqb_neq _ _) Hq), H. reflexivity. Qed.

  Lemma mstep_partial : cross (oprice m) = true -> q < oqty m ->
    mstep cross tk (mkmst q (m :: rest) acc false pops) =
    mkmst 0 (mkord (oid m) (oprice m) (oqty m - q) :: rest) (acc ++ [mktrade tk (oid m) (oprice m) q]) false pops.
  Proof. intros H H2. unfold mstep. cbn. rewrite (proj2 (Nat.eqb_neq _ _) Hq), H, (proj2 (Nat.ltb_lt _ _) H2). reflexivity. Qed.

  Lemma mstep_full : cross (oprice m) = true -> oqty m <= q ->
    mstep cross tk (mkmst q (m :: rest) acc false pops) =
    mkmst (q - oqty m) rest (acc ++ [mktrade tk (oid m) (oprice m) (oqty m)]) false (S pops).
  Proof. intros H H2. unfold mstep. cbn. rewrite (proj2 (Nat.eqb_neq _ _) Hq), H, (proj2 (Nat.ltb_ge _ _) H2). reflexivity. Qed.
End Eqs.

Lemma iter_match : forall N cross tk opp q acc pops,
  (length opp <= N)%nat ->
  exists d, iter N cross tk (mkmst q opp acc false pops) =
    mkmst (mq (match_ cross tk q opp)) (mopp (match_ cross tk q opp)) (acc ++ mts (match_ cross tk q opp)) d
          (pops + length opp - length (mopp (match_ cross tk q opp))).
Proof.
  induction N as [|N IH]; intros cross tk opp q acc pops HN.
  - destruct opp as [|m rest]; [|cbn in HN; lia]. cbn. exists false. rewrite app_nil_r. f_equal. lia.
  - destruct opp as [|m rest].
    + exists false. cbn [iter]. rewrite mstep_nil by reflexivity. rewrite iter_fix by (apply mstep_nil; reflexivity).
      cbn. rewrite app_nil_r. f_equal. lia.
    + destruct (Nat.eqb_spec q 0) as [->|Hq].
      * exists false. cbn [iter]. rewrite mstep_q0 by reflexivity. rewrite iter_fix by (apply mstep_q0; reflexivity).
        cbn [match_]. rewrite Nat.eqb_refl. cbn [mq mopp mts]. rewrite app_nil_r. f_equal. lia.
      * cbn [match_]. rewrite (proj2 (Nat.eqb_neq _ _) Hq).
        destruct (cross (oprice m)) eqn:Hc.
        -- destruct (Nat.ltb_spec q (oqty m)) as [Hlt|Hge].
           ++ exists false. cbn [iter]. rewrite (mstep_partial cross tk q m rest acc pops Hq Hc Hlt).
              rewrite iter_fix by (apply mstep_q0; reflexivity).
              cbn [mq mopp mts length]. f_equal. lia.
           ++ cbn [iter]. rewrite (mstep_full cross tk q m rest acc pops Hq Hc Hge).
              destruct (IH cross tk rest (q - oqty m) (acc ++ [mktrade tk (oid m) (oprice m) (oqty m)]) (S pops) ltac:(cbn in HN; lia)) as [d Hd].
              exists d. cbn [mq mopp mts]. rewrite Hd. f_equal.
              ** rewrite <- app_assoc. reflexivity.
              ** pose proof (match_ids_len cross tk rest (q - oqty m)). cbn [length]. lia.
        -- exists true. cbn [iter]. rewrite (mstep_nocross cross tk q m rest acc pops Hq Hc).
           rewrite iter_fix by (apply mstep_done; reflexivity).
           cbn [mq mopp mts]. rewrite app_nil_r. f_equal. lia.
Qed.

Print Assumptions iter_match.

Lemma iter_S_r N cross tk s : iter (S N) cross tk s = mstep cross tk (iter N cross tk s).
Proof. revert s. induction N as [|N IH]; intros s; [reflexivity|]. cbn [iter]. apply IH. Qed.
