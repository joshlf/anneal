-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V1 positive control: the three canonical foundational axioms, used
legitimately. -/

universe u

theorem v1_control_propext (p q : Prop) (h : p ↔ q) : p = q := propext h

theorem v1_control_quot_sound {α : Sort u} {r : α → α → Prop} {a b : α} (h : r a b) :
    Quot.mk r a = Quot.mk r b := Quot.sound h

theorem v1_control_choice {α : Sort u} (h : Nonempty α) : Nonempty α :=
  ⟨Classical.choice h⟩
