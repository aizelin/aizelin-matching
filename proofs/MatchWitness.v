(** Témoin de [MatchE2E.book_run_binary] et [MatchE2E.book_step_binary] : un état initial concret qui en vérifie toutes
    les hypothèses (les théorèmes ne sont donc pas vides), et exécution calculée du binaire depuis cet état, indépendante
    des preuves du compilateur.  Carnet vide, 2 places par côté, 3 événements.
    Disposition : binaire en 0, pile de 1000 octets, puis les données ; adresse de retour 4096. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine.
From AizelinMatching Require Import Matching Capacity MemOrd GlueSpec RunPure MatchSize Machine Binary BinaryWitness MatchE2E.
Local Open Scope Z_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).
Local Notation B z := (bits.of_Z 32 z).

(** * Disposition des données *)
(** Taille du binaire écrite en clair : les adresses des données sont alors des constantes, que la conversion compare
    sans développer le compilateur. *)
Definition len : Z := 5972.
Lemma len_ok : Z.of_nat (List.length binary_match) = len.
Proof. vm_compute. reflexivity. Qed.
Definition stack_lo0 : word := B len.
Definition stack_hi0 : word := B (len + Z.of_nat 1000).
Definition bk0 : word := stack_hi0.
Definition bids0 : word := Zmod.add (Zmod.add bk0 (B 28)) (B 28).
Definition nbp0 : word := Zmod.add bids0 (B 24).
Definition asks0 : word := Zmod.add nbp0 (B 4).
Definition nap0 : word := Zmod.add asks0 (B 24).
Definition out0 : word := Zmod.add nap0 (B 4).
Definition tmp0 : word := Zmod.add out0 (B 144).
Definition res0 : word := Zmod.add tmp0 (B 16).
Definition ev0 : word := Zmod.add res0 (B 16).
Definition ret0 : word := B 4096.

Definition side0 : list ord := [mkord 0 0 0; mkord 0 0 0].
Definition pad0 : list (word * word * word * word) := repeat (W 0, W 0, W 0, W 0) 9.
Definition es0 : list event := [Limit Sell 1 10 5; Limit Buy 2 12 3; Market Buy 3 1].

Definition ptrs_a : list word := [bids0; nbp0; asks0; nap0; out0; tmp0; res0].
Definition ptrs_b : list word := [asks0; nap0; bids0; nbp0; out0; tmp0; res0].
Definition z4 : list word := [W 0; W 0; W 0; W 0].
Definition data0 : list word :=
  ptrs_a ++ ptrs_b ++ flat_o side0 ++ [W 0] ++ flat_o side0 ++ [W 0] ++ flatw pad0 ++ z4 ++ z4 ++ flat_evs es0.

(** Registres : arguments [args] dans [a0], [a1], ... *)
Definition reg0 (args : list word) (r : Z) : word :=
  if r =? 1 then ret0 else if r =? 2 then stack_hi0 else
  if (10 <=? r) && (r <? 18) then nth (Z.to_nat (r - 10)) args (B 0) else B 0.

Definition init (entry : Z) (args : list word) : RM :=
  init_state binary_match 1000 data0 (B entry) (reg0 args).

Lemma wa_split (a : word) (l1 l2 : list word) (n : Z) (m : mem32 -> Prop) : 4 * Z.of_nat (List.length l1) = n ->
  Lift1Prop.iff1 (wa a (l1 ++ l2)) (sep (wa a l1) (wa (Zmod.add a (B n)) l2)).
Proof. intros <-. apply wa_app. Qed.

Lemma init_data (entry : Z) (args : list word) :
  (ptsto_bytes (B 0) binary_match * mem_available stack_lo0 stack_hi0 *
     (book_data bk0 bids0 nbp0 asks0 nap0 out0 tmp0 res0 empty side0 side0 pad0 (W 0) (W 0) (W 0) (W 0) (W 0) (W 0) (W 0) (W 0)
      * wa ev0 (flat_evs es0)) * emp True)%sep (getMem (init entry args)).
Proof.
  apply (proj2 (sep_emp_True_r _ _)).
  pose proof (init_mem binary_match 1000 data0 (B entry) (reg0 args)) as H.
  specialize (H ltac:(pose proof len_ok; unfold len in *; change (List.length data0) with 87%nat; lia)).
  rewrite len_ok in H. change (B (len + Z.of_nat 1000)) with stack_hi0 in H. change (B len) with stack_lo0 in H.
  change (array scalar32 (bits.of_Z 32 4)) with (wa (mem := mem32)) in H.
  (* la mémoire est abstraite avant de découper les mots, pour rester la même dans le but *)
  change (getMem (init_state binary_match 1000 data0 (B entry) (reg0 args))) with (getMem (init entry args)) in H.
  revert H. generalize (getMem (init entry args)). intros m0 H.
  unfold data0 in H.
  seprewrite_in (@wa_app mem32 _ stack_hi0 ptrs_a) H.
  change (4 * Z.of_nat (List.length ptrs_a)) with 28 in H.
  seprewrite_in (@wa_app mem32 _ (Zmod.add stack_hi0 (B 28)) ptrs_b) H.
  change (4 * Z.of_nat (List.length ptrs_b)) with 28 in H.
  change (Zmod.add (Zmod.add stack_hi0 (B 28)) (B 28)) with bids0 in H.
  seprewrite_in (@wa_app mem32 _ bids0 (flat_o side0)) H.
  change (4 * Z.of_nat (List.length (flat_o side0))) with 24 in H. change (Zmod.add bids0 (B 24)) with nbp0 in H.
  seprewrite_in (@wa_app mem32 _ nbp0 [W 0]) H.
  change (4 * Z.of_nat (List.length [W 0])) with 4 in H. change (Zmod.add nbp0 (B 4)) with asks0 in H.
  seprewrite_in (@wa_app mem32 _ asks0 (flat_o side0)) H.
  change (4 * Z.of_nat (List.length (flat_o side0))) with 24 in H. change (Zmod.add asks0 (B 24)) with nap0 in H.
  seprewrite_in (@wa_app mem32 _ nap0 [W 0]) H.
  change (4 * Z.of_nat (List.length [W 0])) with 4 in H. change (Zmod.add nap0 (B 4)) with out0 in H.
  seprewrite_in (@wa_app mem32 _ out0 (flatw pad0)) H.
  change (4 * Z.of_nat (List.length (flatw pad0))) with 144 in H. change (Zmod.add out0 (B 144)) with tmp0 in H.
  seprewrite_in (@wa_app mem32 _ tmp0 z4) H.
  change (4 * Z.of_nat (List.length z4)) with 16 in H. change (Zmod.add tmp0 (B 16)) with res0 in H.
  seprewrite_in (@wa_app mem32 _ res0 z4) H.
  change (4 * Z.of_nat (List.length z4)) with 16 in H. change (Zmod.add res0 (B 16)) with ev0 in H.
  unfold book_data, bk0. change (Zmod.add stack_hi0 (B (28))) with (Zmod.add stack_hi0 (bits.of_Z 32 28)).
  change (flat_o (rev (bids empty) ++ side0)) with (flat_o side0).
  change (flat_o (rev (asks empty) ++ side0)) with (flat_o side0).
  change (W (List.length (bids empty))) with (W 0). change (W (List.length (asks empty))) with (W 0).
  change [bids0; nbp0; asks0; nap0; out0; tmp0; res0] with ptrs_a.
  change [asks0; nap0; bids0; nbp0; out0; tmp0; res0] with ptrs_b.
  change [W 0; W 0; W 0; W 0] with z4.
  ecancel_assumption.
Qed.

Lemma init_stack : 4 * req_stack_match <= Zmod.unsigned (Zmod.sub stack_hi0 stack_lo0) /\
                   Zmod.unsigned (Zmod.sub stack_hi0 stack_lo0) mod 4 = 0.
Proof.
  assert (E : Zmod.unsigned (Zmod.sub stack_hi0 stack_lo0) = 1000) by (vm_compute; reflexivity).
  rewrite E. split; [vm_compute; discriminate|reflexivity].
Qed.

Lemma ok_side : Forall ord_ok (bids empty) /\ Forall ord_ok (asks empty).
Proof. split; constructor. Qed.

Definition args_run : list word := [bk0; ev0; W 3; W 2].
Definition args_step : list word := [bk0; W 0; W 1; W 1; W 10; W 5; W 2].

(** Les hypothèses de [book_run_binary] sont satisfaites. *)
Theorem book_run_binary_init : exists k final,
  steps k (init entry_run args_run) = Some final /\ getPc final = ret0 /\
  (ptsto_bytes (B 0) binary_match * mem_available stack_lo0 stack_hi0 *
     run_post bk0 ev0 bids0 nbp0 asks0 nap0 out0 tmp0 res0 empty pad0 es0 2 * emp True)%sep (getMem final).
Proof.
  destruct (book_run_binary (init entry_run args_run) (B 0) stack_lo0 stack_hi0 ret0 bk0 ev0 (W 3) (W 2)
              bids0 nbp0 asks0 nap0 out0 tmp0 res0 empty side0 side0 pad0
              (W 0) (W 0) (W 0) (W 0) (W 0) (W 0) (W 0) (W 0) es0 2 (emp True)) as (k & final & Hs & Hpc & Hm & _).
  - apply init_data.
  - apply init_xaddrs.
  - reflexivity.
  - exact (proj1 init_stack).
  - exact (proj2 init_stack).
  - reflexivity.
  - reflexivity.
  - exact (regs_of_get (reg0 args_run) 1 ltac:(lia)).
  - reflexivity.
  - exact (regs_of_get (reg0 args_run) 2 ltac:(lia)).
  - exact (regs_of_get (reg0 args_run) 10 ltac:(lia)).
  - exact (regs_of_get (reg0 args_run) 11 ltac:(lia)).
  - exact (regs_of_get (reg0 args_run) 12 ltac:(lia)).
  - exact (regs_of_get (reg0 args_run) 13 ltac:(lia)).
  - intros r H. eexists. exact (regs_of_get (reg0 args_run) r H).
  - discriminate.
  - unfold run_args. repeat match goal with |- _ /\ _ => split end;
      try reflexivity; try exact inv_empty; try (cbn; lia); try apply ok_side.
    repeat constructor; cbn; lia.
  - exists k, final. auto.
Qed.

(** Les hypothèses de [book_step_binary] sont satisfaites (ordre d'achat à cours limité sur le carnet vide). *)
Theorem book_step_binary_init : exists n final,
  steps n (init entry_step args_step) = Some final /\ getPc final = ret0 /\
  (ptsto_bytes (B 0) binary_match * mem_available stack_lo0 stack_hi0 *
     step_post bk0 bids0 nbp0 asks0 nap0 out0 tmp0 res0 empty pad0 (Limit Buy 1 10 5) 2 *
     (wa ev0 (flat_evs es0) * emp True))%sep (getMem final).
Proof.
  destruct (book_step_binary (init entry_step args_step) (B 0) stack_lo0 stack_hi0 ret0 bk0 (W 0) (W 1) (W 1) (W 10) (W 5)
              (W 2) bids0 nbp0 asks0 nap0 out0 tmp0 res0 empty side0 side0 pad0
              (W 0) (W 0) (W 0) (W 0) (W 0) (W 0) (W 0) (W 0) (Limit Buy 1 10 5) 2 (wa ev0 (flat_evs es0) * emp True)%sep)
    as (n & final & Hs & Hpc & Hm & _).
  - pose proof (init_data entry_step args_step) as H. ecancel_assumption.
  - apply init_xaddrs.
  - reflexivity.
  - exact (proj1 init_stack).
  - exact (proj2 init_stack).
  - reflexivity.
  - reflexivity.
  - exact (regs_of_get (reg0 args_step) 1 ltac:(lia)).
  - reflexivity.
  - exact (regs_of_get (reg0 args_step) 2 ltac:(lia)).
  - exact (regs_of_get (reg0 args_step) 10 ltac:(lia)).
  - exact (regs_of_get (reg0 args_step) 11 ltac:(lia)).
  - exact (regs_of_get (reg0 args_step) 12 ltac:(lia)).
  - exact (regs_of_get (reg0 args_step) 13 ltac:(lia)).
  - exact (regs_of_get (reg0 args_step) 14 ltac:(lia)).
  - exact (regs_of_get (reg0 args_step) 15 ltac:(lia)).
  - exact (regs_of_get (reg0 args_step) 16 ltac:(lia)).
  - intros r H. eexists. exact (regs_of_get (reg0 args_step) r H).
  - discriminate.
  - unfold step_args. repeat match goal with |- _ /\ _ => split end;
      try reflexivity; try (intros _; reflexivity); try exact inv_empty; try (cbn; lia); try apply ok_side.
  - exists n, final. auto.
Qed.

(** * Contre-épreuve : exécution calculée du binaire (sans les théorèmes ni le compilateur prouvé) *)
(** Un seul calcul par exécution (fait au [Qed]).  Après les 3 événements : il reste la vente 1 (prix 10) avec une
    unité ; aucun achat au repos. *)
Example run_state :
  observe ret0 [asks0; Zmod.add asks0 (B 4); Zmod.add asks0 (B 8); nap0; nbp0] (init entry_run args_run)
  = Some [Some 1; Some 10; Some 1; Some 1; Some 0].
Proof. vm_cast_no_check (eq_refl (Some [Some 1; Some 10; Some 1; Some 1; Some 0])). Qed.
(** Un pas sur le carnet vide : l'achat est mis au repos. *)
Example step_state :
  observe ret0 [bids0; Zmod.add bids0 (B 4); Zmod.add bids0 (B 8); nbp0] (init entry_step args_step)
  = Some [Some 1; Some 10; Some 5; Some 1].
Proof. vm_cast_no_check (eq_refl (Some [Some 1; Some 10; Some 5; Some 1])). Qed.

Print Assumptions book_run_binary_init.
Print Assumptions book_step_binary_init.
