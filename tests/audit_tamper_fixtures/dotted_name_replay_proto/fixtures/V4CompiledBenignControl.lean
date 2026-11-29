-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/-! V4 positive control (compiled, target role): benign `panic` / `outOfBounds`
slots, a neutral `export`, default arguments, and total recursion. -/

namespace Workspace

inductive Outcome where
  | normal (value : Nat)
  | panic
  | outOfBounds

structure Handlers where
  panic : Nat
  fallback : Nat := 2

def onPanic : Handlers := { panic := 1 }

def readPanic (h : Handlers) : Nat := h.panic

def classify : Outcome → Nat
  | .normal v => v
  | .panic => 0
  | .outOfBounds => 1

def withDefault (x : Nat := 3) : Nat := x

def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + n + 1

theorem sumTo_zero : sumTo 0 = 0 := rfl

end Workspace

namespace Workspace.Api

export Workspace (sumTo)

end Workspace.Api
