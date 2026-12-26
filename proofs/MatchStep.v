(** Preuves des fonctions bedrock2 de src/MatchCode.v contre le modèle d'état de spec/MatchingImpl.v. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Classes.RelationClasses.
Import ListNotations.
From AizelinMatching Require Import Matching MatchingImpl MatchCode MemOrd Tactics.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

  Global Instance spec_of_ms_stop : spec_of "ms_stop" :=
    fnspec! "ms_stop" st / (q nt d pops : word) R,
    { requires k t m := m =* wa st [q; nt; d; pops] * R;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\ M =* wa st [q; nt; bits.of_Z 32 1; pops] * R }.

  Lemma ms_stop_ok : program_logic_goal_for_function! ms_stop.
  Proof.
    repeat straightline.
    seprewrite_in wa4 H.
    repeat straightline.
    split; [close_trace|].
    subst a v. coqutil.Map.SeparationLogic.seprewrite (wa4 st q nt (bits.of_Z 32 1) pops). ecancel_assumption.
  Qed.

  Global Instance spec_of_ms_full : spec_of "ms_full" :=
    fnspec! "ms_full" out st rc tid / (q nt d pops id price qty x0 x1 x2 x3 : word) R,
    { requires k t m := m =* wa st [q; nt; d; pops] * wa rc [id; price; qty] *
                           wa (Zmod.add out (Zmod.mul nt (bits.of_Z 32 16))) [x0; x1; x2; x3] * R;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\
        M =* wa st [Zmod.sub q qty; Zmod.add nt (bits.of_Z 32 1); d; Zmod.add pops (bits.of_Z 32 1)] * wa rc [id; price; qty] *
             wa (Zmod.add out (Zmod.mul nt (bits.of_Z 32 16))) [tid; id; price; qty] * R }.

  Lemma ms_full_ok : program_logic_goal_for_function! ms_full.
  Proof.
    repeat straightline.
    seprewrite_in wa4 H. seprewrite_in wa3 H.
    match type of H with context [wa (Zmod.add out (Zmod.mul nt _)) _] => seprewrite_in wa4 H end.
    repeat straightline.
    split; [|].
    { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
    wa_goal. ecancel_assumption.
  Qed.

  Global Instance spec_of_ms_part : spec_of "ms_part" :=
    fnspec! "ms_part" out st rc tid / (q nt d pops id price qty x0 x1 x2 x3 : word) R,
    { requires k t m := m =* wa st [q; nt; d; pops] * wa rc [id; price; qty] *
                           wa (Zmod.add out (Zmod.mul nt (bits.of_Z 32 16))) [x0; x1; x2; x3] * R;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\
        M =* wa st [bits.of_Z 32 0; Zmod.add nt (bits.of_Z 32 1); d; pops] * wa rc [id; price; Zmod.sub qty q] *
             wa (Zmod.add out (Zmod.mul nt (bits.of_Z 32 16))) [tid; id; price; q] * R }.

  Lemma ms_part_ok : program_logic_goal_for_function! ms_part.
  Proof.
    repeat straightline.
    seprewrite_in wa4 H. seprewrite_in wa3 H.
    match type of H with context [wa (Zmod.add out (Zmod.mul nt _)) _] => seprewrite_in wa4 H end.
    repeat straightline.
    split; [|].
    { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
    wa_goal. ecancel_assumption.
  Qed.

  Global Instance spec_of_match_step : spec_of "match_step" :=
    fnspec! "match_step" a n out st p buy tid /
      (s : mst) (stale : list ord) (pad : list (word * word * word * word)) (bn pn tn : nat) (b : bool) R,
    { requires k t m := m =* wa a (flat_o ((rev (scur s) ++ stale)%list)) * stm st s * wa out ((flat_t (sacc s) ++ flatw pad)%list) * R /\
        n = W bn /\ p = W pn /\ buy = W (b2n b) /\ tid = W tn /\
        bn = (List.length (scur s) + spops s)%nat /\ Z.of_nat bn < 2 ^ 32 /\ Z.of_nat pn < 2 ^ 32 /\
        Forall ord_ok (scur s) /\ Z.of_nat (sq s) < 2 ^ 32 /\
        (List.length (sacc s) = spops s \/ sq s = 0%nat) /\ (bn < List.length (sacc s) + List.length pad)%nat;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\
        exists stale' pad', M =* wa a (flat_o ((rev (scur (mstep (cross_of b pn) tn s)) ++ stale')%list)) *
              stm st (mstep (cross_of b pn) tn s) * wa out ((flat_t (sacc (mstep (cross_of b pn) tn s)) ++ flatw pad')%list) * R /\
          (List.length (sacc (mstep (cross_of b pn) tn s)) + List.length pad' = List.length (sacc s) + List.length pad)%nat /\
          (List.length (scur (mstep (cross_of b pn) tn s)) + List.length stale' = List.length (scur s) + List.length stale)%nat }.

  Ltac fin_same Hs stale pad :=
    split; [close_trace|];
    exists stale, pad; split;
    [ rewrite Hs; unfold stm; cbn [sq scur sacc sdone spops]; wa_goal; ecancel_assumption | split; rewrite Hs; reflexivity ].

  Lemma match_step_ok : program_logic_goal_for_function! match_step.
  Proof.
    repeat straightline.
    destruct s as [q0 cur acc dn pp]. cbn [sq scur sacc sdone spops] in *.
    unfold stm in H2. cbn [sq scur sacc sdone spops] in H2. seprewrite_in wa4 H2.
    repeat straightline.
    hnf. eexists. eexists. split; [repeat straightline|].
    split; intros Hv.
    - destruct dn eqn:Hd; [exfalso; apply Hv; subst v; cbn; vm_compute; reflexivity|].
      clear Hv.
      hnf. eexists. eexists. split; [repeat straightline|].
      split; intros Hv.
      + destruct (Nat.eqb_spec q0 0) as [E0|Hq]; [exfalso; apply Hv; subst q; rewrite E0; vm_compute; reflexivity|].
        clear Hv.
        hnf. eexists. eexists. split; [repeat straightline|].
        split; intros Hv.
        * apply ub_iff in Hv. subst pops n. rewrite W_ltb in Hv by (subst bn; lia).
          apply Nat.ltb_lt in Hv.
          destruct cur as [|m0 rest]; [subst bn; cbn in Hv; lia|].
          assert (Erc : Zmod.add a (Zmod.mul (Zmod.sub (Zmod.sub (W bn) (W pp)) (bits.of_Z 32 1)) (bits.of_Z 32 12)) = Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (3 * Datatypes.length rest)))) by (subst bn; apply rc_addr).
          destruct pad as [|[[[x0 x1] x2] x3] pad1]; [subst bn; cbn in H13; destruct H12 as [H12|H12]; lia|].
          assert (Hacc : Datatypes.length acc = pp) by (destruct H12 as [H12|H12]; [exact H12|contradiction]).
          rewrite flat_o_rev_cons in H2. change (flatw ((x0, x1, x2, x3) :: pad1)) with ([x0; x1; x2; x3] ++ flatw pad1) in H2.
          seprewrite_in (wa_app a (flat_o (rev rest)) (enc_o m0 ++ flat_o stale)) H2.
          seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev rest)))))) (enc_o m0) (flat_o stale)) H2.
          rewrite flat_o_length, length_rev in H2.
          rewrite <- Erc in H2.
          unfold enc_o in H2. seprewrite_in wa3 H2.
          seprewrite_in (wa_app out (flat_t acc) ([x0; x1; x2; x3] ++ flatw pad1)) H2.
          seprewrite_in (wa_app (Zmod.add out (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_t acc))))) [x0; x1; x2; x3] (flatw pad1)) H2.
          rewrite flat_t_length, <- slot_addr in H2.
          repeat straightline.
          assert (Hbd : Z.of_nat (oprice m0) < 2 ^ 32) by (inversion H10 as [|? ? [_ [Hb' _]] _]; exact Hb').
          assert (Hbq : Z.of_nat (oqty m0) < 2 ^ 32) by (inversion H10 as [|? ? [_ [_ Hb']] _]; exact Hb').
          destruct b eqn:Hb.
          { hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2.
            { exfalso. unfold buy in Hv2. vm_compute in Hv2. congruence. }
            repeat straightline.
            hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv3.
            - unfold ok, mp, p in Hv3. apply (not_ltb_iff pn (oprice m0) H9 Hbd) in Hv3.
              assert (Hcr : cross_of true pn (oprice m0) = true) by exact Hv3.
              hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv4.
              + unfold q in Hv4. apply (lt_ub_iff q0 (oqty m0) H11 Hbq) in Hv4. apply Nat.ltb_lt in Hv4.
                seprewrite_in wa4 H2.
                repeat straightline.
                straightline_call.
                { wa_goal. ecancel_assumption. }
                intros (-> & -> & (kk & ->) & Hm). repeat straightline.
                split; [close_trace|].
                exists stale, pad1.
                rewrite (mstep_partial (cross_of true pn) tn q0 m0 rest acc pp Hq Hcr Hv4).
                cbn [scur sacc]. split; [|split; [cbn [sacc]; rewrite length_app; cbn [Datatypes.length]; cbn [Datatypes.length] in *; lia|cbn [Datatypes.length]; lia]].
                rewrite flat_o_rev_cons. cbn [oqty oid oprice].
                rewrite flat_t_app. cbn [flat_t flat_map enc_t tk tm tp tq]. rewrite app_nil_r, <- app_assoc. cbn [app].
                coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev rest)) (enc_o (mkord (oid m0) (oprice m0) (oqty m0 - q0)) ++ flat_o stale)).
                coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev rest)))))) (enc_o (mkord (oid m0) (oprice m0) (oqty m0 - q0))) (flat_o stale)).
                rewrite flat_o_length, length_rev. rewrite <- Erc.
                unfold enc_t. cbn [tk tm tp tq].
                coqutil.Map.SeparationLogic.seprewrite (wa_app out (flat_t acc) ([W tn; W (oid m0); W (oprice m0); W q0] ++ flatw pad1)).
                coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add out (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_t acc))))) [W tn; W (oid m0); W (oprice m0); W q0] (flatw pad1)).
                rewrite flat_t_length, <- slot_addr.
                unfold stm. cbn [sq scur sacc sdone spops]. rewrite length_app. cbn [Datatypes.length]. rewrite Nat.add_1_r, W_S.
                unfold enc_o. cbn [oqty oid oprice]. rewrite (W_sub (oqty m0) q0) by lia.
                unfold rc, tid in Hm. cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in Hm |- *.
                change (W 0) with (Zmod.of_Z (2 ^ 32) 0). ecancel_assumption.
              + unfold q in Hv4. apply ub_iff0 in Hv4. rewrite (W_ltb q0 (oqty m0) H11 Hbq) in Hv4. apply Nat.ltb_ge in Hv4.
                seprewrite_in wa4 H2.
                repeat straightline.
                straightline_call.
                { wa_goal. ecancel_assumption. }
                intros (-> & -> & (kk & ->) & Hm). repeat straightline.
                split; [close_trace|].
                exists (m0 :: stale), pad1.
                rewrite (mstep_full (cross_of true pn) tn q0 m0 rest acc pp Hq Hcr Hv4).
                cbn [scur sacc]. split; [|split; [cbn [sacc]; rewrite length_app; cbn [Datatypes.length]; cbn [Datatypes.length] in *; lia|cbn [Datatypes.length]; lia]].
                rewrite flat_o_app. change (flat_o (m0 :: stale)) with (enc_o m0 ++ flat_o stale).
                rewrite flat_t_app. cbn [flat_t flat_map enc_t tk tm tp tq]. rewrite app_nil_r, <- app_assoc. cbn [app].
                unfold enc_t. cbn [tk tm tp tq].
                coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev rest)) (enc_o m0 ++ flat_o stale)).
                coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev rest)))))) (enc_o m0) (flat_o stale)).
                rewrite flat_o_length, length_rev. rewrite <- Erc.
                coqutil.Map.SeparationLogic.seprewrite (wa_app out (flat_t acc) ([W tn; W (oid m0); W (oprice m0); W (oqty m0)] ++ flatw pad1)).
                coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add out (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_t acc))))) [W tn; W (oid m0); W (oprice m0); W (oqty m0)] (flatw pad1)).
                rewrite flat_t_length, <- slot_addr.
                unfold stm. cbn [sq scur sacc sdone spops]. rewrite length_app. cbn [Datatypes.length]. rewrite Nat.add_1_r, W_S.
                rewrite (W_sub q0 (oqty m0)) by lia. rewrite (W_S pp).
                unfold enc_o. cbn [oqty oid oprice].
                unfold rc, tid in Hm. cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in Hm |- *.
                ecancel_assumption.
            - unfold ok, mp, p in Hv3.
              assert (Hcr : cross_of true pn (oprice m0) = false).
              { destruct (cross_of true pn (oprice m0)) eqn:E; [exfalso|reflexivity].
                apply (proj2 (not_ltb_iff pn (oprice m0) H9 Hbd)) in E. congruence. }
              repeat straightline.
              straightline_call.
              { wa_goal. ecancel_assumption. }
              intros (-> & -> & (kk & ->) & Hm). repeat straightline.
              split; [close_trace|].
              exists stale, ((x0, x1, x2, x3) :: pad1).
              rewrite (mstep_nocross (cross_of true pn) tn q0 m0 rest acc pp Hq Hcr).
              cbn [scur sacc]. split; [|split; [cbn [Datatypes.length]; lia|cbn [Datatypes.length]; lia]].
              rewrite flat_o_rev_cons.
              coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev rest)) (enc_o m0 ++ flat_o stale)).
              coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev rest)))))) (enc_o m0) (flat_o stale)).
              rewrite flat_o_length, length_rev. rewrite <- Erc.
              change (flatw ((x0, x1, x2, x3) :: pad1)) with ([x0; x1; x2; x3] ++ flatw pad1).
              coqutil.Map.SeparationLogic.seprewrite (wa_app out (flat_t acc) ([x0; x1; x2; x3] ++ flatw pad1)).
              coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add out (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_t acc))))) [x0; x1; x2; x3] (flatw pad1)).
              rewrite flat_t_length, <- slot_addr.
              unfold stm. cbn [sq scur sacc sdone spops]. unfold enc_o. 
              coqutil.Map.SeparationLogic.seprewrite (wa3 (Zmod.add a (Zmod.mul (Zmod.sub (Zmod.sub (W bn) (W pp)) (bits.of_Z 32 1)) (bits.of_Z 32 12))) (W (oid m0)) (W (oprice m0)) (W (oqty m0))).
              cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in Hm |- *.
              change (b2n true) with 1%nat. change (W 1) with (Zmod.of_Z (2 ^ 32) 1).
              ecancel_assumption.
          }
          { hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2; [|exfalso; unfold buy in Hv2; vm_compute in Hv2; congruence].
            repeat straightline.
            hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv3.
            - unfold ok, mp, p in Hv3. apply (not_ltb_iff (oprice m0) pn Hbd H9) in Hv3.
              assert (Hcr : cross_of false pn (oprice m0) = true) by exact Hv3.
              hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv4.
              + unfold q in Hv4. apply (lt_ub_iff q0 (oqty m0) H11 Hbq) in Hv4. apply Nat.ltb_lt in Hv4.
                seprewrite_in wa4 H2.
                repeat straightline.
                straightline_call.
                { wa_goal. ecancel_assumption. }
                intros (-> & -> & (kk & ->) & Hm). repeat straightline.
                split; [close_trace|].
                exists stale, pad1.
                rewrite (mstep_partial (cross_of false pn) tn q0 m0 rest acc pp Hq Hcr Hv4).
                cbn [scur sacc]. split; [|split; [cbn [sacc]; rewrite length_app; cbn [Datatypes.length]; cbn [Datatypes.length] in *; lia|cbn [Datatypes.length]; lia]].
                rewrite flat_o_rev_cons. cbn [oqty oid oprice].
                rewrite flat_t_app. cbn [flat_t flat_map enc_t tk tm tp tq]. rewrite app_nil_r, <- app_assoc. cbn [app].
                coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev rest)) (enc_o (mkord (oid m0) (oprice m0) (oqty m0 - q0)) ++ flat_o stale)).
                coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev rest)))))) (enc_o (mkord (oid m0) (oprice m0) (oqty m0 - q0))) (flat_o stale)).
                rewrite flat_o_length, length_rev. rewrite <- Erc.
                unfold enc_t. cbn [tk tm tp tq].
                coqutil.Map.SeparationLogic.seprewrite (wa_app out (flat_t acc) ([W tn; W (oid m0); W (oprice m0); W q0] ++ flatw pad1)).
                coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add out (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_t acc))))) [W tn; W (oid m0); W (oprice m0); W q0] (flatw pad1)).
                rewrite flat_t_length, <- slot_addr.
                unfold stm. cbn [sq scur sacc sdone spops]. rewrite length_app. cbn [Datatypes.length]. rewrite Nat.add_1_r, W_S.
                unfold enc_o. cbn [oqty oid oprice]. rewrite (W_sub (oqty m0) q0) by lia.
                unfold rc, tid in Hm. cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in Hm |- *.
                change (W 0) with (Zmod.of_Z (2 ^ 32) 0). ecancel_assumption.
              + unfold q in Hv4. apply ub_iff0 in Hv4. rewrite (W_ltb q0 (oqty m0) H11 Hbq) in Hv4. apply Nat.ltb_ge in Hv4.
                seprewrite_in wa4 H2.
                repeat straightline.
                straightline_call.
                { wa_goal. ecancel_assumption. }
                intros (-> & -> & (kk & ->) & Hm). repeat straightline.
                split; [close_trace|].
                exists (m0 :: stale), pad1.
                rewrite (mstep_full (cross_of false pn) tn q0 m0 rest acc pp Hq Hcr Hv4).
                cbn [scur sacc]. split; [|split; [cbn [sacc]; rewrite length_app; cbn [Datatypes.length]; cbn [Datatypes.length] in *; lia|cbn [Datatypes.length]; lia]].
                rewrite flat_o_app. change (flat_o (m0 :: stale)) with (enc_o m0 ++ flat_o stale).
                rewrite flat_t_app. cbn [flat_t flat_map enc_t tk tm tp tq]. rewrite app_nil_r, <- app_assoc. cbn [app].
                unfold enc_t. cbn [tk tm tp tq].
                coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev rest)) (enc_o m0 ++ flat_o stale)).
                coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev rest)))))) (enc_o m0) (flat_o stale)).
                rewrite flat_o_length, length_rev. rewrite <- Erc.
                coqutil.Map.SeparationLogic.seprewrite (wa_app out (flat_t acc) ([W tn; W (oid m0); W (oprice m0); W (oqty m0)] ++ flatw pad1)).
                coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add out (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_t acc))))) [W tn; W (oid m0); W (oprice m0); W (oqty m0)] (flatw pad1)).
                rewrite flat_t_length, <- slot_addr.
                unfold stm. cbn [sq scur sacc sdone spops]. rewrite length_app. cbn [Datatypes.length]. rewrite Nat.add_1_r, W_S.
                rewrite (W_sub q0 (oqty m0)) by lia. rewrite (W_S pp).
                unfold enc_o. cbn [oqty oid oprice].
                unfold rc, tid in Hm. cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in Hm |- *.
                ecancel_assumption.
            - unfold ok, mp, p in Hv3.
              assert (Hcr : cross_of false pn (oprice m0) = false).
              { destruct (cross_of false pn (oprice m0)) eqn:E; [exfalso|reflexivity].
                apply (proj2 (not_ltb_iff (oprice m0) pn Hbd H9)) in E. congruence. }
              repeat straightline.
              straightline_call.
              { wa_goal. ecancel_assumption. }
              intros (-> & -> & (kk & ->) & Hm). repeat straightline.
              split; [close_trace|].
              exists stale, ((x0, x1, x2, x3) :: pad1).
              rewrite (mstep_nocross (cross_of false pn) tn q0 m0 rest acc pp Hq Hcr).
              cbn [scur sacc]. split; [|split; [cbn [Datatypes.length]; lia|cbn [Datatypes.length]; lia]].
              rewrite flat_o_rev_cons.
              coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev rest)) (enc_o m0 ++ flat_o stale)).
              coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev rest)))))) (enc_o m0) (flat_o stale)).
              rewrite flat_o_length, length_rev. rewrite <- Erc.
              change (flatw ((x0, x1, x2, x3) :: pad1)) with ([x0; x1; x2; x3] ++ flatw pad1).
              coqutil.Map.SeparationLogic.seprewrite (wa_app out (flat_t acc) ([x0; x1; x2; x3] ++ flatw pad1)).
              coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add out (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_t acc))))) [x0; x1; x2; x3] (flatw pad1)).
              rewrite flat_t_length, <- slot_addr.
              unfold stm. cbn [sq scur sacc sdone spops]. unfold enc_o. 
              coqutil.Map.SeparationLogic.seprewrite (wa3 (Zmod.add a (Zmod.mul (Zmod.sub (Zmod.sub (W bn) (W pp)) (bits.of_Z 32 1)) (bits.of_Z 32 12))) (W (oid m0)) (W (oprice m0)) (W (oqty m0))).
              cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in Hm |- *.
              change (b2n true) with 1%nat. change (W 1) with (Zmod.of_Z (2 ^ 32) 1).
              ecancel_assumption.
          }
        * repeat straightline.
          apply ub_iff0 in Hv. subst pops n. rewrite W_ltb in Hv by (subst bn; lia).
          apply Nat.ltb_ge in Hv.
          assert (Hc : cur = []) by (destruct cur; [reflexivity|subst bn; cbn in Hv; lia]).
          fin_same (mstep_nil (cross_of b pn) tn (mkmst q0 cur acc false pp) Hc) stale pad.
      + repeat straightline.
        assert (E0 : q0 = 0%nat).
        { destruct (Nat.eqb_spec q0 0) as [E0|Hq]; [exact E0|exfalso]. unfold q in Hv. change (Zmod.of_Z (2 ^ 32) 0) with (W 0) in Hv. rewrite (W_eqb q0 0 H11 ltac:(cbn; lia)), (proj2 (Nat.eqb_neq _ _) Hq) in Hv. vm_compute in Hv. discriminate. }
        fin_same (mstep_q0 (cross_of b pn) tn (mkmst q0 cur acc false pp) E0) stale pad.
    - destruct dn eqn:Hd.
      + repeat straightline. fin_same (mstep_done (cross_of b pn) tn (mkmst q0 cur acc true pp) eq_refl) stale pad.
      + exfalso. unfold v in Hv. vm_compute in Hv. discriminate.
  Qed.
End WithParameters.
