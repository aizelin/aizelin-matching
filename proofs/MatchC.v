(** Sortie C du code bedrock2 (back-end ToCString) pour le test croisé sous QEMU RV32IM. *)
Require Import bedrock2.ToCString bedrock2.Syntax coqutil.Macros.WithBaseName.
Require Import Coq.Strings.String Coq.Lists.List.
From AizelinMatching Require Import MatchCode GlueCode RunCode.
Import ListNotations.
Local Open Scope string_scope.
Definition prog : list (string * Syntax.func) :=
  [("ms_stop", ms_stop); ("ms_full", ms_full); ("ms_part", ms_part); ("match_step", match_step); ("match_run", match_run);
   ("ins_stop", ins_stop); ("ins_move", ins_move); ("ins_step", ins_step); ("ins_put", ins_put); ("ins_run", ins_run);
   ("cx_copy", cx_copy); ("cx_step", cx_step); ("cx_run", cx_run); ("has_step", has_step); ("has_run", has_run);
   ("lim_check", lim_check); ("lim_match", lim_match); ("lim_rest", lim_rest); ("limit", limit); ("market", market);
   ("cancel_side", cancel_side); ("cancel", cancel); ("book_step", book_step); ("book_run", book_run)].
Redirect "match_c_out" Compute (ToCString.c_module prog).
