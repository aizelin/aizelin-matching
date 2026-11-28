(** Représentation mémoire : listes de mots de 32 bits (tableaux de scalaires), ordres à 3 mots, échanges à 4 mots. *)
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import bedrock2.Scalars bedrock2.Array.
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
Definition ord_ok (o : ord) : Prop := (oid o < 2 ^ 32)%nat /\ (oprice o < 2 ^ 32)%nat /\ (oqty o < 2 ^ 32)%nat.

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

Ltac wa_goal :=
  repeat (match goal with
  | |- context [wa ?a [?w0; ?w1; ?w2; ?w3]] => coqutil.Map.SeparationLogic.seprewrite (wa4 a w0 w1 w2 w3)
  | |- context [wa ?a [?w0; ?w1; ?w2]] => coqutil.Map.SeparationLogic.seprewrite (wa3 a w0 w1 w2)
  end).
