(* Scénario calculé : priorité prix-temps, exécution partielle, market, cancel. *)
From AizelinMatching Require Import Matching Capacity Priority.
From Stdlib Require Import List. Import ListNotations.

Definition evs : list event :=
  [ Limit Sell 1 101 5; Limit Sell 2 100 3; Limit Sell 3 100 4;   (* asks : 2(100x3) 3(100x4) 1(101x5) *)
    Limit Buy 4 100 5;                                            (* prend 2 (3) puis 3 (2) *)
    Market Buy 5 6;                                               (* prend 3 (2) puis 1 (4) *)
    Limit Buy 6 99 2; Cancel 6; Limit Buy 7 101 9 ].              (* repose, annulé, prend 1 (1) et repose 8 *)

Example t_run : run empty evs =
  (mkbook [mkord 7 101 8] [],
   [mktrade 4 2 100 3; mktrade 4 3 100 2; mktrade 5 3 100 2; mktrade 5 1 101 4; mktrade 7 1 101 1]).
Proof. vm_compute. reflexivity. Qed.

Example t_reject_dup : let b := fst (run empty [Limit Buy 1 10 5]) in step b (Limit Sell 1 10 5) = mkresult b [] 0 5.
Proof. vm_compute. reflexivity. Qed.

(* Capacité 1 : la deuxième vente est refusée (statut 2), la spécification non bornée l'aurait posée. *)
Example t_cap_refus : run_cap 1 empty [Limit Sell 1 101 5; Limit Sell 2 100 3] = (mkbook [] [mkord 1 101 5], []).
Proof. vm_compute. reflexivity. Qed.
Example t_cap_statut : status_cap 1 (mkbook [] [mkord 1 101 5]) (Limit Sell 2 100 3) = 2.
Proof. vm_compute. reflexivity. Qed.
(* Le test de place précède l'appariement : un achat qui s'exécuterait en entier est refusé si les achats sont pleins. *)
Example t_cap_croise :
  let b := mkbook [mkord 1 90 1] [mkord 2 100 3] in
  step_cap 1 b (Limit Buy 9 100 1) = mkresult b [] 0 1 /\
  rtrades (step b (Limit Buy 9 100 1)) = [mktrade 9 2 100 1].
Proof. vm_compute. split; reflexivity. Qed.
(* Capacité suffisante : même résultat que la spécification non bornée. *)
Example t_cap_large : run_cap 8 empty evs = run empty evs.
Proof. vm_compute. reflexivity. Qed.

(* Conservation ordre par ordre : l'ordre 3 (100 x 4) donne 2 au preneur 4 et garde 2 ; l'ordre 2 donne ses 3. *)
Example t_per_order :
  let b := fst (run empty (firstn 3 evs)) in
  let r := step b (Limit Buy 4 100 5) in
  (rmq 3 (asks b), rmq 3 (asks (rbook r)), traded 3 (rtrades r), traded 2 (rtrades r), traded 1 (rtrades r)) = (4, 2, 2, 3, 0).
Proof. vm_compute. reflexivity. Qed.
(* Ordre au marché qui abandonne : le côté opposé est vide après. *)
Example t_market_epuise :
  let r := step (mkbook [] [mkord 1 101 2]) (Market Buy 7 5) in rdropped r = 3 /\ asks (rbook r) = [].
Proof. vm_compute. split; reflexivity. Qed.

(* Exécution partielle devant un second ordre de même prix : l'ordre entamé reste devant. *)
Definition two_asks : list ord := [mkord 1 100 5; mkord 2 100 4].
Example t_partial_front :
  rbook (step (mkbook [] two_asks) (Market Buy 9 2)) = mkbook [] [mkord 1 100 3; mkord 2 100 4].
Proof. vm_compute. reflexivity. Qed.

(* Contre-épreuve de [step_queue_kept] : un appariement qui renvoie le teneur entamé en queue de son niveau de prix fait les
   mêmes échanges, garde les mêmes quantités et un côté trié, mais ne conserve plus la file. *)
Definition match_requeue (R : nat -> nat -> bool) (cross : nat -> bool) (taker q : nat) (opp : list ord) : mres :=
  let r := match_ cross taker q opp in
  match mopp r with
  | m :: rest =>
    if existsb (fun t => Nat.eqb (tm t) (oid m)) (mts r) then mkmres (mq r) (insert R m rest) (mts r) else r
  | [] => r
  end.
Example t_requeue :
  let r := match_requeue Rask (fun _ => true) 9 2 two_asks in
  mts r = rtrades (step (mkbook [] two_asks) (Market Buy 9 2)) /\
  mopp r = [mkord 2 100 4; mkord 1 100 3] /\ ~ queue_kept two_asks (mopp r).
Proof.
  intros r. assert (E : mopp r = [mkord 2 100 4; mkord 1 100 3]) by reflexivity.
  split; [reflexivity|]. split; [exact E|]. rewrite E. intros [k H]. unfold two_asks in H.
  destruct k as [|[|k]]; cbn [skipn] in H; destruct H as [H|(m & rest & q & Hs & _ & H)];
    try rewrite skipn_nil in H; try rewrite skipn_nil in Hs; try discriminate H; try discriminate Hs;
    injection Hs as <- <-; discriminate H.
Qed.
