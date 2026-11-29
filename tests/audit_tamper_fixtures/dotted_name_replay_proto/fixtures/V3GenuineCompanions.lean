-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/-! V3 positive control: total recursive definitions with genuine `_unsafe_rec`
companions. -/

def okStructural : Nat → Nat
  | 0 => 0
  | n + 1 => okStructural n + 1

def okWellFounded (n : Nat) : Nat :=
  if h : n = 0 then 0 else okWellFounded (n - 1) + 1
termination_by n
decreasing_by exact Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos

theorem okStructural_zero : okStructural 0 = 0 := rfl
