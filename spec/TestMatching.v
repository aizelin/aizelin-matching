(* Scénario calculé : priorité prix-temps, exécution partielle, market, cancel. *)
From AizelinMatching Require Import Matching.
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
