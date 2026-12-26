(** Outils des témoins : état initial concret (binaire en 0, pile juste après, puis les mots de données), et exécution
    calculée du binaire, sans le théorème ni le compilateur prouvé. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.LowerPipeline compiler.Registers.
Require coqutil.Word.LittleEndianList.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine.
From AizelinMatching Require Import Machine.
Local Open Scope Z_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).
Local Notation words a ws := (array scalar32 (bits.of_Z 32 4) a ws).
Local Notation W z := (bits.of_Z 32 z).

Definition word_bytes (ws : list word) : list byte := flat_map (fun w => LittleEndianList.le_split 4 (Zmod.unsigned w)) ws.
Definition mem0 (bin : list byte) (stk : nat) (ws : list word) : mem32 :=
  map.of_list_word_at (W 0) (bin ++ repeat Byte.x00 stk ++ word_bytes ws).
Definition regs_of (f : Z -> word) : regs32 :=
  fold_right (fun k m => map.put m (Z.of_nat k) (f (Z.of_nat k))) map.empty (seq 1 31).
Definition init_state (bin : list byte) (stk : nat) (ws : list word) (pc : word) (f : Z -> word) : RM :=
  {| getRegs := regs_of f;
     getPc := pc;
     getNextPc := Zmod.add pc (W 4);
     getMem := mem0 bin stk ws;
     getXAddrs := List.map (fun k => W (Z.of_nat k)) (seq 0 (List.length bin));
     getLog := [];
     getTrace := Some [] |}.

Lemma W_add (a b : Z) : Zmod.add (W a) (W b) = W (a + b).
Proof. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add, !bits.unsigned_of_Z. symmetry. apply Z.add_mod. lia. Qed.

Lemma word_bytes_length ws : List.length (word_bytes ws) = (4 * List.length ws)%nat.
Proof.
  induction ws as [|w ws IH]; [reflexivity|]. unfold word_bytes in *. cbn [flat_map].
  rewrite length_app, LittleEndianList.length_le_split, IH. cbn [List.length]. lia.
Qed.

Lemma bytes_words (ws : list word) : forall (a : word) (m : mem32),
  ptsto_bytes a (word_bytes ws) m -> words a ws m.
Proof.
  induction ws as [|w ws IH]; intros a m H; [exact H|].
  unfold ptsto_bytes, word_bytes in H. cbn [flat_map] in H. fold (word_bytes ws) in H.
  seprewrite_in (@array_append' 32 _ mem32 _ byte) H.
  repeat apply (proj1 (sep_emp_True_r _ _)) in H.
  cbn [array]. eapply Proper_sep_impl1; [| |exact H].
  - intros m1 H1. unfold scalar32, truncated_word, truncated_scalar.
    assert (Hlen : Z.of_nat (length (LittleEndianList.le_split 4 (Zmod.unsigned w))) <= 2 ^ 32)
      by (rewrite LittleEndianList.length_le_split; lia).
    exact (proj1 (array1_iff_eq_of_list_word_at a _ Hlen m1) H1).
  - intros m2 H2. apply IH.
    replace (Zmod.add a (W 4)) with
      (Zmod.add a (Zmod.mul (W 1) (W (Z.of_nat (length (LittleEndianList.le_split 4 (Zmod.unsigned w))))))); [exact H2|].
    rewrite LittleEndianList.length_le_split. f_equal.
Qed.

(** Trois blocs d'octets contigus, séparés. *)
Lemma bytes3 (p q r : word) (a b c : list byte) (m : mem32) :
  q = Zmod.add p (Zmod.mul (W 1) (W (Z.of_nat (length a)))) ->
  r = Zmod.add q (Zmod.mul (W 1) (W (Z.of_nat (length b)))) ->
  ptsto_bytes p (a ++ b ++ c) m -> (ptsto_bytes p a * ptsto_bytes q b * ptsto_bytes r c)%sep m.
Proof.
  intros -> -> H. unfold ptsto_bytes in *.
  seprewrite_in (@array_append' 32 _ mem32 _ byte) H. seprewrite_in (@array_append' 32 _ mem32 _ byte) H.
  ecancel_assumption.
Qed.

Lemma next_block (a b : Z) : W (a + b) = Zmod.add (W a) (Zmod.mul (W 1) (W b)).
Proof. change (W 1) with (@Zmod.one (2 ^ 32)). rewrite Zmod.mul_1_l, W_add. reflexivity. Qed.

Lemma init_mem (bin : list byte) (stk : nat) (ws : list word) (pc : word) (f : Z -> word) :
  Z.of_nat (List.length bin + stk + 4 * List.length ws) < 2 ^ 32 ->
  (ptsto_bytes (W 0) bin *
   mem_available (W (Z.of_nat (List.length bin))) (W (Z.of_nat (List.length bin) + Z.of_nat stk)) *
   words (W (Z.of_nat (List.length bin) + Z.of_nat stk)) ws)%sep (getMem (init_state bin stk ws pc f)).
Proof.
  intros Hfit. cbn [getMem init_state]. unfold mem0.
  assert (H : ptsto_bytes (W 0) (bin ++ repeat Byte.x00 stk ++ word_bytes ws) (mem0 bin stk ws)).
  { assert (Hlen : Z.of_nat (length (bin ++ repeat Byte.x00 stk ++ word_bytes ws)) <= 2 ^ 32).
    { rewrite !length_app, repeat_length, word_bytes_length. lia. }
    exact (proj2 (array1_iff_eq_of_list_word_at (map := mem32) (W 0) _ Hlen _) eq_refl). }
  assert (H' : (ptsto_bytes (W 0) bin * ptsto_bytes (W (Z.of_nat (List.length bin))) (repeat Byte.x00 stk) *
                ptsto_bytes (W (Z.of_nat (List.length bin) + Z.of_nat stk)) (word_bytes ws))%sep (mem0 bin stk ws)).
  { apply bytes3; [| |exact H].
    - rewrite <- next_block. reflexivity.
    - rewrite repeat_length. apply next_block. }
  unfold mem0 in H'. eapply Proper_sep_impl1; [| |exact H'].
  - intros m1 H1. eapply Proper_sep_impl1; [reflexivity| |exact H1].
    intros m2 H2. exists (repeat Byte.x00 stk). apply sep_emp_l. split; [|exact H2].
    rewrite repeat_length, Zmod.unsigned_sub, !bits.unsigned_of_Z, <- Zminus_mod, Z.mod_small by lia. lia.
  - intros m3 H3. apply bytes_words. exact H3.
Qed.

Lemma init_xaddrs (bin : list byte) (stk : nat) (ws : list word) (pc : word) (f : Z -> word) :
  forall i, 0 <= i < Z.of_nat (List.length bin) -> In (Zmod.add (W 0) (W i)) (getXAddrs (init_state bin stk ws pc f)).
Proof.
  intros i Hi. cbn [getXAddrs init_state].
  apply in_map_iff. exists (Z.to_nat i). split; [|apply in_seq; lia].
  rewrite Z2Nat.id by lia. rewrite W_add. reflexivity.
Qed.

Lemma regs_of_get (f : Z -> word) (r : Z) : 0 < r < 32 -> map.get (regs_of f) r = Some (f r).
Proof.
  intros Hr. unfold regs_of.
  assert (G : forall ks k, In k ks ->
    map.get (fold_right (fun k m => map.put m (Z.of_nat k) (f (Z.of_nat k))) (map.empty : regs32) ks) (Z.of_nat k)
    = Some (f (Z.of_nat k))).
  { induction ks as [|j ks IH]; intros k H; [destruct H|]. cbn [fold_right].
    destruct (Z.eq_dec (Z.of_nat j) (Z.of_nat k)) as [E|E].
    - rewrite E, map.get_put_same. reflexivity.
    - rewrite map.get_put_diff by congruence. apply IH. destruct H; [subst; congruence|assumption]. }
  specialize (G (seq 1 31) (Z.to_nat r) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in G by lia. exact G.
Qed.

(** * Exécution calculée *)
Fixpoint run_to (ret : word) (fuel : nat) (m : RM) : option (nat * RM) :=
  if Zmod.eqb (getPc m) ret then Some (0%nat, m) else
  match fuel with
  | O => None
  | S f => match stepf m with
           | Some m1 => match run_to ret f m1 with Some (n, mf) => Some (S n, mf) | None => None end
           | None => None
           end
  end.

(** Les mots aux adresses [addrs] après le retour. *)
Definition observe (ret : word) (addrs : list word) (m : RM) : option (list (option Z)) :=
  match run_to ret 20000 m with
  | Some (_, mf) => Some (List.map (fun a => option_map (@Zmod.unsigned _) (load access_size.four (getMem mf) a)) addrs)
  | None => None
  end.
