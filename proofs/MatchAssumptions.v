(** Axiomes des théorèmes du jalon 2. *)
From AizelinMatching Require Import MatchingImpl MatchStep MatchRun.
Print Assumptions MatchingImpl.iter_match.
Print Assumptions MatchStep.ms_stop_ok.
Print Assumptions MatchStep.ms_full_ok.
Print Assumptions MatchStep.ms_part_ok.
Print Assumptions MatchStep.match_step_ok.
Print Assumptions MatchRun.match_run_ok.
From AizelinMatching Require Import InsertImpl CancelImpl InsertStep CancelStep.
Print Assumptions InsertImpl.iiter_insert.
Print Assumptions InsertStep.ins_step_ok.
Print Assumptions InsertStep.ins_put_ok.
Print Assumptions InsertStep.ins_run_ok.
Print Assumptions CancelImpl.cancel_model.
Print Assumptions CancelStep.cx_copy_ok.
Print Assumptions CancelStep.cx_step_ok.
Print Assumptions CancelStep.cx_run_ok.
From AizelinMatching Require Import HasId.
Print Assumptions HasId.has_step_ok.
Print Assumptions HasId.has_run_ok.
From AizelinMatching Require Import GlueSpec Glue.
Print Assumptions Glue.lim_check_ok.
Print Assumptions Glue.lim_match_ok.
Print Assumptions Glue.lim_rest_ok.
Print Assumptions Glue.limit_ok.
Print Assumptions Glue.market_ok.
Print Assumptions Glue.cancel_side_ok.
Print Assumptions Glue.cancel_ok.
Print Assumptions Glue.book_step_ok.
From AizelinMatching Require Import RunPure Run.
Print Assumptions Run.book_run_ok.
