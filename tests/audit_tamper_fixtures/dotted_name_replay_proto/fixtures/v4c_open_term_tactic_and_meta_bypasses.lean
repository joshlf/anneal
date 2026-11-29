-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- V4a/V4c/V4e tamper fixture: term/tactic `open ... in`, `where`/`let rec`
-- equation root squatting, top-level `namespace _root_`, unsafe `export`,
-- `unsafeCast`, `notation`, and `bv_decide` (accepted by `preflight`).

def termOpenStd : Nat := open Std in Async.block

def termOpenProof : Nat := open Proof in x

theorem tacOpenStd : True := by
  open Std in
  exact Async.block

theorem tacOpenProof : True := by
  open Proof in
  exact trivial

def whereEqnsSquat : Nat := g 0
where
  _root_.Proof.g
    | 0 => 0
    | n + 1 => n

def letRecEqnsSquat : Nat :=
  let rec _root_.Proof.h
    | 0 => 0
    | n + 1 => n
  h 0

namespace _root_.Workspace
def literalRootNs : Nat := 0
end _root_.Workspace

export Array (mapMUnsafe)

def unsafeCastEscape := unsafeCast

notation "b2TargetNotation" => 0

theorem bvDecideBad : True := by bv_decide
