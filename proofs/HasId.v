(** Recherche d'identifiant : [has_run] écrit dans [st] le résultat de [existsb (Nat.eqb i) (ids l)]. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Classes.RelationClasses Bool.
Import ListNotations.
From AizelinMatching Require Import Matching MatchCode MemOrd Tactics Loop.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).

(** Résultat après j éléments de A (ordre mémoire) : drapeau. *)
Definition hasf (i : nat) (A : list ord) : bool := existsb (fun o => Nat.eqb (oid o) i) A.

Section WithParameters.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_has_step : spec_of "has_step" :=
    fnspec! "has_step" a st id t / (D r : list ord) (x : ord) (i : nat) (z : word) R,
    { requires k tr m := m =* wa a ((flat_o D ++ (enc_o x ++ flat_o r))%list) * wa st [z] * R /\
        id = W i /\ t = W (List.length D) /\ ord_ok x /\ Z.of_nat i < 2 ^ 32;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        M =* wa a ((flat_o D ++ (enc_o x ++ flat_o r))%list) *
             wa st [if Nat.eqb (oid x) i then bits.of_Z 32 1 else z] * R }.

  Lemma wa1 (a w : word) : Lift1Prop.iff1 (wa a [w]) (scalar32 a w).
  Proof. unfold wa. rewrite array_cons, array_nil. rewrite sep_emp_True_r. reflexivity. Qed.

  Lemma has_step_ok : program_logic_goal_for_function! has_step.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa1 Hm.
    seprewrite_in (wa_app a (flat_o D) (enc_o x ++ flat_o r)) Hm.
    seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o x) (flat_o r)) Hm.
    rewrite flat_o_length in Hm. rewrite <- (put_addr a (Datatypes.length D)) in Hm.
    change (enc_o x) with [W (oid x); W (oprice x); W (oqty x)] in Hm. seprewrite_in wa3 Hm.
    repeat straightline.
    match goal with Hq : ord_ok x |- _ => destruct Hq as (Hx1 & Hx2 & Hx3) end.
    hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
    - repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end).
      apply ub_iff in Hv. rewrite (W_eqb (oid x) i Hx1 ltac:(assumption)) in Hv. apply Nat.eqb_eq in Hv.
      repeat straightline. split; [close_trace|].
      rewrite (proj2 (Nat.eqb_eq _ _) Hv).
      cbn [andb]. 
      coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o D) (enc_o x ++ flat_o r)).
      coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o x) (flat_o r)).
      rewrite flat_o_length. rewrite <- (put_addr a (Datatypes.length D)).
      change (enc_o x) with [W (oid x); W (oprice x); W (oqty x)]. wa_goal.
      coqutil.Map.SeparationLogic.seprewrite (wa1 st (bits.of_Z 32 1)).
      repeat (match goal with y := _ |- _ => subst y end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
      ecancel_assumption.
    - repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end).
      apply ub_iff0 in Hv. rewrite (W_eqb (oid x) i Hx1 ltac:(assumption)) in Hv. apply Nat.eqb_neq in Hv.
      repeat straightline. split; [close_trace|].
      rewrite (proj2 (Nat.eqb_neq _ _) Hv).
      coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o D) (enc_o x ++ flat_o r)).
      coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o x) (flat_o r)).
      rewrite flat_o_length. rewrite <- (put_addr a (Datatypes.length D)).
      change (enc_o x) with [W (oid x); W (oprice x); W (oqty x)]. wa_goal.
      coqutil.Map.SeparationLogic.seprewrite (wa1 st z).
      repeat (match goal with y := _ |- _ => subst y end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
      ecancel_assumption.
  Qed.
End WithParameters.
