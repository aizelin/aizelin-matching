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

Example t_reject_dup : rrested (step (fst (run empty [Limit Buy 1 10 5])) (Limit Sell 1 10 5)) = 0.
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
