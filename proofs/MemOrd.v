(** Représentation mémoire : listes de mots de 32 bits (tableaux de scalaires), ordres à 3 mots, échanges à 4 mots. *)
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import bedrock2.Scalars bedrock2.Array bedrock2.ZnWords.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia.
Import ListNotations.
From AizelinMatching Require Import Matching MatchingImpl.
Local Open Scope Z_scope.

Local Notation word := (bits 32).
Definition W (n : nat) : word := bits.of_Z 32 (Z.of_nat n).
Definition b2n (b : bool) : nat := if b then 1%nat else 0%nat.
Definition enc_o (o : ord) : list word := [W (oid o); W (oprice o); W (oqty o)].
Definition enc_t (t : trade) : list word := [W (tk t); W (tm t); W (tp t); W (tq t)].
Definition flat_o (l : list ord) : list word := flat_map enc_o l.
Definition flat_t (l : list trade) : list word := flat_map enc_t l.
Definition ord_ok (o : ord) : Prop := (Z.of_nat (oid o) < 2 ^ 32 /\ Z.of_nat (oprice o) < 2 ^ 32 /\ Z.of_nat (oqty o) < 2 ^ 32)%Z.

Section Mem.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Definition wa (a : word) (ws : list word) : mem -> Prop := array scalar32 (bits.of_Z 32 4) a ws.
  Definition stm (st : word) (s : mst) : mem -> Prop :=
    wa st [W (sq s); W (length (sacc s)); W (b2n (sdone s)); W (spops s)].

  Lemma addr_add (a : word) (x y : Z) :
    Zmod.add (Zmod.add a (bits.of_Z 32 x)) (bits.of_Z 32 y) = Zmod.add a (bits.of_Z 32 (x + y)).
  Proof.
    apply Zmod.unsigned_inj. rewrite !Zmod.unsigned_add, !bits.unsigned_of_Z.
    repeat (first [rewrite Z.add_mod_idemp_r by lia | rewrite Z.add_mod_idemp_l by lia]).
    f_equal. lia.
  Qed.

  Lemma wa_app a l1 l2 :
    Lift1Prop.iff1 (wa a (l1 ++ l2)) (sep (wa a l1) (wa (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (length l1)))) l2)).
  Proof.
    unfold wa. rewrite array_append. reflexivity.
  Qed.

  Lemma wa_cons a x l :
    Lift1Prop.iff1 (wa a (x :: l)) (sep (scalar32 a x) (wa (Zmod.add a (bits.of_Z 32 4)) l)).
  Proof. unfold wa. rewrite array_cons. reflexivity. Qed.
End Mem.

Declare Scope zmod_scope.
Section Mem4.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Local Notation "x + y" := (Zmod.add x y) : zmod_scope.
  Local Open Scope zmod_scope.

  Lemma wa4 (a w0 w1 w2 w3 : word) :
    Lift1Prop.iff1 (wa a [w0; w1; w2; w3])
      (sep (scalar32 a w0) (sep (scalar32 (a + bits.of_Z 32 4) w1) (sep (scalar32 (a + bits.of_Z 32 8) w2) (scalar32 (a + bits.of_Z 32 12) w3)))).
  Proof.
    unfold wa. rewrite !array_cons, array_nil.
    rewrite !addr_add. cbn [Z.add].
    rewrite sep_emp_True_r. reflexivity.
  Qed.
End Mem4.

Section Mem3.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Local Notation "x + y" := (Zmod.add x y) : zmod_scope.
  Local Open Scope zmod_scope.

  Lemma wa3 (a w0 w1 w2 : word) :
    Lift1Prop.iff1 (wa a [w0; w1; w2])
      (sep (scalar32 a w0) (sep (scalar32 (a + bits.of_Z 32 4) w1) (scalar32 (a + bits.of_Z 32 8) w2))).
  Proof.
    unfold wa. rewrite !array_cons, array_nil.
    rewrite !addr_add. cbn [Z.add].
    rewrite sep_emp_True_r. reflexivity.
  Qed.
End Mem3.


Definition flatw (l : list (word * word * word * word)) : list word :=
  flat_map (fun '(a, b, c, d) => [a; b; c; d]) l.
Definition cross_of (buy : bool) (p : nat) : nat -> bool :=
  if buy then fun a => Nat.leb a p else fun a => Nat.leb p a.

Lemma W_S n : W (S n) = Zmod.add (W n) (bits.of_Z 32 1).
Proof. unfold W. apply Zmod.unsigned_inj. rewrite Nat2Z.inj_succ, Zmod.unsigned_add, !bits.unsigned_of_Z. rewrite Z.add_mod_idemp_l by lia. try (f_equal; lia). Qed.
Lemma W_sub a b : (b <= a)%nat -> W (a - b) = Zmod.sub (W a) (W b).
Proof. intros H. unfold W. apply Zmod.unsigned_inj. rewrite Nat2Z.inj_sub by exact H. rewrite Zmod.unsigned_sub, !bits.unsigned_of_Z. rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r by lia. reflexivity. Qed.
Lemma W_unsigned n : (Z.of_nat n < 2 ^ 32) -> Zmod.unsigned (W n) = Z.of_nat n.
Proof. intros H. unfold W. rewrite bits.unsigned_of_Z_small; [reflexivity|]. split; lia. Qed.
Lemma W_inj a b : (Z.of_nat a < 2 ^ 32) -> (Z.of_nat b < 2 ^ 32) -> W a = W b -> a = b.
Proof. intros Ha Hb H. apply (f_equal Zmod.unsigned) in H. rewrite !W_unsigned in H by assumption. lia. Qed.

(** Conditions de bedrock2 : une comparaison vaut 1 ou 0. *)
Lemma ub_iff (c : bool) : Zmod.unsigned (if c then (1%Zmod : word) else (0%Zmod : word)) <> 0 <-> c = true.
Proof. destruct c; vm_compute; split; intros; congruence. Qed.
Lemma ub_iff0 (c : bool) : Zmod.unsigned (if c then (1%Zmod : word) else (0%Zmod : word)) = 0 <-> c = false.
Proof. destruct c; vm_compute; split; intros; congruence. Qed.
Lemma eqb_b2w_0 (c : bool) : Zmod.eqb (if c then (1%Zmod : word) else (0%Zmod : word)) (0%Zmod : word) = negb c.
Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma W0 : W 0 = (0%Zmod : word). Proof. reflexivity. Qed.
Lemma W1 : W 1 = (1%Zmod : word). Proof. reflexivity. Qed.
Lemma W_ltb a b : (Z.of_nat a < 2 ^ 32)%Z -> (Z.of_nat b < 2 ^ 32)%Z ->
  (Zmod.unsigned (W a) <? Zmod.unsigned (W b))%Z = Nat.ltb a b.
Proof.
  intros Ha Hb. rewrite !W_unsigned by assumption.
  destruct (Nat.ltb_spec a b) as [H|H]; [apply Z.ltb_lt|apply Z.ltb_ge]; lia.
Qed.
Lemma W_eqb a b : (Z.of_nat a < 2 ^ 32)%Z -> (Z.of_nat b < 2 ^ 32)%Z -> Zmod.eqb (W a) (W b) = Nat.eqb a b.
Proof.
  intros Ha Hb. destruct (Zmod.eqb_spec (W a) (W b)) as [H|H]; destruct (Nat.eqb_spec a b) as [H2|H2]; try reflexivity; exfalso.
  - apply H2. apply W_inj; assumption.
  - apply H. rewrite H2. reflexivity.
Qed.

Lemma flat_o_length l : length (flat_o l) = (3 * length l)%nat.
Proof. unfold flat_o. induction l as [|o t IH]; cbn [flat_map length]; [reflexivity|]. rewrite length_app, IH. unfold enc_o. cbn [length]. lia. Qed.
Lemma flat_t_length l : length (flat_t l) = (4 * length l)%nat.
Proof. unfold flat_t. induction l as [|o t IH]; cbn [flat_map length]; [reflexivity|]. rewrite length_app, IH. unfold enc_t. cbn [length]. lia. Qed.
Lemma flat_o_app l1 l2 : flat_o (l1 ++ l2) = flat_o l1 ++ flat_o l2.
Proof. apply flat_map_app. Qed.
Lemma flat_t_app l1 l2 : flat_t (l1 ++ l2) = flat_t l1 ++ flat_t l2.
Proof. apply flat_map_app. Qed.
Lemma flat_o_rev_cons m rest stale :
  flat_o ((rev (m :: rest) ++ stale)%list) = (flat_o (rev rest) ++ (enc_o m ++ flat_o stale))%list.
Proof. unfold flat_o. cbn [rev]. rewrite <- app_assoc, flat_map_app. cbn [app flat_map]. reflexivity. Qed.

Lemma rc_addr (a : word) r pp :
  Zmod.add a (Zmod.mul (Zmod.sub (Zmod.sub (W (S r + pp)) (W pp)) (bits.of_Z 32 1)) (bits.of_Z 32 12))
  = Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (3 * r))).
Proof.
  unfold W. rewrite Nat2Z.inj_add, Nat2Z.inj_succ, Nat2Z.inj_mul. ZnWords.
Qed.

Lemma slot_addr (out : word) k :
  Zmod.add out (Zmod.mul (W k) (bits.of_Z 32 16)) = Zmod.add out (bits.of_Z 32 (4 * Z.of_nat (4 * k))).
Proof. unfold W. rewrite Nat2Z.inj_mul. ZnWords. Qed.

Lemma W_eqb0 k : (Z.of_nat k < 2 ^ 32)%Z -> k <> 0%nat -> Zmod.eqb (W k) (0%Zmod : word) = false.
Proof.
  intros H Hk. change (0%Zmod : word) with (W 0). rewrite W_eqb by (try assumption; lia). destruct k; [contradiction|reflexivity].
Qed.

Lemma not_ltb_iff x y : (Z.of_nat x < 2 ^ 32)%Z -> (Z.of_nat y < 2 ^ 32)%Z ->
  (Zmod.unsigned (if Zmod.eqb (if (Zmod.unsigned (W x) <? Zmod.unsigned (W y))%Z then (1%Zmod : word) else (0%Zmod : word)) (Zmod.of_Z (2 ^ 32) 0)
        then (1%Zmod : word) else (0%Zmod : word)) <> 0 <-> Nat.leb y x = true)%Z.
Proof.
  intros Hx Hy. rewrite W_ltb by assumption.
  destruct (Nat.ltb_spec x y) as [H|H]; destruct (Nat.leb_spec y x) as [H2|H2]; try lia; vm_compute; split; intros; try congruence; auto.
Qed.

Lemma lt_ub_iff x y : (Z.of_nat x < 2 ^ 32)%Z -> (Z.of_nat y < 2 ^ 32)%Z ->
  (Zmod.unsigned (if (Zmod.unsigned (W x) <? Zmod.unsigned (W y))%Z then (1%Zmod : word) else (0%Zmod : word)) <> 0 <-> Nat.ltb x y = true)%Z.
Proof.
  intros Hx Hy. rewrite W_ltb by assumption. destruct (Nat.ltb x y); vm_compute; split; intros; congruence.
Qed.

Section Mem2.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Local Notation "x + y" := (Zmod.add x y) : zmod_scope.
  Local Open Scope zmod_scope.
  Lemma wa2 (a w0 w1 : word) :
    Lift1Prop.iff1 (wa a [w0; w1]) (sep (scalar32 a w0) (scalar32 (a + bits.of_Z 32 4) w1)).
  Proof. unfold wa. rewrite !array_cons, array_nil. rewrite sep_emp_True_r. reflexivity. Qed.
End Mem2.

Lemma ins_addr (a : word) r :
  Zmod.add a (Zmod.mul (Zmod.sub (W (S r)) (bits.of_Z 32 1)) (bits.of_Z 32 12)) = Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (3 * r))).
Proof. unfold W. rewrite Nat2Z.inj_succ, Nat2Z.inj_mul. ZnWords. Qed.
Lemma put_addr (a : word) r :
  Zmod.add a (Zmod.mul (W r) (bits.of_Z 32 12)) = Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (3 * r))).
Proof. unfold W. rewrite Nat2Z.inj_mul. ZnWords. Qed.

Section Mem7.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Local Notation "x + y" := (Zmod.add x y) : zmod_scope.
  Local Open Scope zmod_scope.
  Lemma wa7 (a w0 w1 w2 w3 w4 w5 w6 : word) :
    Lift1Prop.iff1 (wa a [w0; w1; w2; w3; w4; w5; w6])
      (sep (scalar32 a w0) (sep (scalar32 (a + bits.of_Z 32 4) w1) (sep (scalar32 (a + bits.of_Z 32 8) w2)
        (sep (scalar32 (a + bits.of_Z 32 12) w3) (sep (scalar32 (a + bits.of_Z 32 16) w4)
          (sep (scalar32 (a + bits.of_Z 32 20) w5) (scalar32 (a + bits.of_Z 32 24) w6))))))).
  Proof.
    unfold wa. rewrite !array_cons, array_nil.
    rewrite !addr_add. cbn [Z.add].
    rewrite sep_emp_True_r. reflexivity.
  Qed.
End Mem7.

Ltac wa_goal :=
  repeat (match goal with
  | |- context [wa ?a [?w0; ?w1; ?w2; ?w3; ?w4; ?w5; ?w6]] => coqutil.Map.SeparationLogic.seprewrite (wa7 a w0 w1 w2 w3 w4 w5 w6)
  | |- context [wa ?a [?w0; ?w1; ?w2; ?w3]] => coqutil.Map.SeparationLogic.seprewrite (wa4 a w0 w1 w2 w3)
  | |- context [wa ?a [?w0; ?w1; ?w2]] => coqutil.Map.SeparationLogic.seprewrite (wa3 a w0 w1 w2)
  | |- context [wa ?a [?w0; ?w1]] => coqutil.Map.SeparationLogic.seprewrite (wa2 a w0 w1)
  end).

Lemma W_pred r : Zmod.sub (W (S r)) (bits.of_Z 32 1) = W r.
Proof. unfold W. rewrite Nat2Z.inj_succ. ZnWords. Qed.

Definition Rof (isb : bool) : nat -> nat -> bool := if isb then Rbid else Rask.
Lemma flat_o_rev_cons2 h t X : (flat_o (rev (h :: t)) ++ X)%list = (flat_o (rev t) ++ (enc_o h ++ X))%list.
Proof. unfold flat_o. cbn [rev]. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r, <- app_assoc. reflexivity. Qed.

Lemma eq0_ub (k : nat) : (Z.of_nat k < 2 ^ 32)%Z ->
  (Zmod.unsigned (if Zmod.eqb (W k) (Zmod.of_Z (2 ^ 32) 0) then (1%Zmod : word) else (0%Zmod : word)) <> 0 <-> k = 0%nat)%Z.
Proof.
  intros H. change (Zmod.of_Z (2 ^ 32) 0) with (W 0). rewrite (W_eqb k 0 H) by (cbn; lia).
  destruct k; vm_compute; split; intros; congruence.
Qed.

Lemma put_addr0 (a : word) r :
  Zmod.add a (Zmod.mul (W (r + 0)) (bits.of_Z 32 12)) = Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (3 * r))).
Proof. rewrite Nat.add_0_r. apply put_addr. Qed.

Lemma or_cond q (h : bool) : (Z.of_nat q < 2 ^ 32)%Z ->
  (Zmod.unsigned (Zmod.or (if Zmod.eqb (W q) (Zmod.of_Z (2 ^ 32) 0) then (1%Zmod : word) else (0%Zmod : word)) (W (b2n h))) <> 0
   <-> (Nat.eqb q 0 || h)%bool = true)%Z.
Proof.
  intros H. change (Zmod.of_Z (2 ^ 32) 0) with (W 0). rewrite (W_eqb q 0 H) by (cbn; lia).
  destruct (Nat.eqb q 0), h; vm_compute; split; intros; congruence.
Qed.

Lemma or_cond0 q (h : bool) : (Z.of_nat q < 2 ^ 32)%Z ->
  Zmod.unsigned (Zmod.or (if Zmod.eqb (W q) (Zmod.of_Z (2 ^ 32) 0) then (1%Zmod : word) else (0%Zmod : word)) (W (b2n h))) = 0
   -> (Nat.eqb q 0 || h)%bool = false.
Proof.
  intros H H0. destruct ((Nat.eqb q 0 || h)%bool) eqn:E; [|reflexivity].
  exfalso. pose proof (proj2 (or_cond q h H) E) as H1. apply H1. exact H0.
Qed.

Lemma ne0_cond k : (Z.of_nat k < 2 ^ 32)%Z ->
  (Zmod.unsigned (if Zmod.eqb (if Zmod.eqb (W k) (Zmod.of_Z (2 ^ 32) 0) then (1%Zmod : word) else (0%Zmod : word)) (Zmod.of_Z (2 ^ 32) 0)
        then (1%Zmod : word) else (0%Zmod : word)) <> 0 <-> k <> 0%nat)%Z.
Proof.
  intros H. change (Zmod.of_Z (2 ^ 32) 0) with (W 0). rewrite (W_eqb k 0 H) by (cbn; lia).
  destruct k; vm_compute; split; intros; congruence.
Qed.

Lemma insert_length R o l : length (insert R o l) = S (length l).
Proof. induction l as [|h t IH]; cbn; [reflexivity|]. destruct (R (oprice h) (oprice o)); cbn; [rewrite IH|]; reflexivity. Qed.

Lemma match_cross_ext (c1 c2 : nat -> bool) tk : forall O q,
  (forall o, In o O -> c1 (oprice o) = c2 (oprice o)) -> match_ c1 tk q O = match_ c2 tk q O.
Proof.
  induction O as [|m rest IH]; intros q H; cbn [match_]; [reflexivity|].
  rewrite (H m (or_introl eq_refl)). destruct (Nat.eqb q 0); [reflexivity|].
  destruct (c2 (oprice m)); [|reflexivity].
  destruct (Nat.ltb q (oqty m)); [reflexivity|].
  rewrite (IH (q - oqty m)%nat); [reflexivity|]. intros o Ho. apply H. right. exact Ho.
Qed.

Lemma adr_eq (a : word) (x y z : Z) : x = (y + z)%Z ->
  Zmod.add (Zmod.add a (bits.of_Z 32 y)) (bits.of_Z 32 z) = Zmod.add a (bits.of_Z 32 x).
Proof. intros ->. apply addr_add. Qed.

Lemma W_add a b : W (a + b) = Zmod.add (W a) (W b).
Proof. unfold W. rewrite Nat2Z.inj_add. ZnWords. Qed.
