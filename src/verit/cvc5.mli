(**************************************************************************)
(*                                                                        *)
(*     SMTCoq                                                             *)
(*     Copyright (C) 2011 - 2021                                          *)
(*                                                                        *)
(*     See file "AUTHORS" for the list of authors                         *)
(*                                                                        *)
(*   This file is distributed under the terms of the CeCILL-C licence     *)
(*                                                                        *)
(**************************************************************************)


open Common

val parse_certif :
  RocqInterface.id ->
  RocqInterface.id ->
  RocqInterface.id ->
  RocqInterface.id ->
  RocqInterface.id -> RocqInterface.id -> RocqInterface.id -> string -> string -> unit
val checker : string -> string -> unit
val checker_debug : string -> string -> unit
val theorem : RocqInterface.id -> string -> string -> unit
val tactic : EConstr.t -> RocqVersionCompat.constr_expr list -> RocqInterface.tactic
val tactic_no_check : EConstr.t -> RocqVersionCompat.constr_expr list -> RocqInterface.tactic
