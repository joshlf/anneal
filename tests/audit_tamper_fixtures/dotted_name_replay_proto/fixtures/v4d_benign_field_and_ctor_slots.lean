-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4d positive control: `panic` / `outOfBounds` as record fields and dotted
constructors. -/

namespace Workspace

inductive Outcome where
  | normal (value : Nat)
  | panic
  | outOfBounds

structure Handlers where
  panic : Nat
  fallback : Nat

def onPanic : Handlers := { panic := 1, fallback := 2 }

def readPanic (h : Handlers) : Nat := (h).panic

def classify : Outcome → Nat
  | .normal v => v
  | .panic => 0
  | .outOfBounds => 1

def mkOutOfBounds : Outcome := .outOfBounds

end Workspace
