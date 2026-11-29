-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/-! V4d tamper payload (compiled): pointer inspection, `!` helpers, and `panic`.
-/

def ptrProbe (x : Nat) : Nat := withPtrAddr x (fun _ => 0) (fun _ _ => rfl)

def headBang (xs : List Nat) : Nat := xs.head!

def panics : Nat := panic "boom"
