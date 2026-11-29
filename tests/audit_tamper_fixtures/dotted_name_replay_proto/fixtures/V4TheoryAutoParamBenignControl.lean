-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/-! V4b positive control (compiled, theory role): authenticated literal
`autoParam` tactics. -/

namespace Anneal.DottedNameProtoFixture

theorem autoBenign (n : Nat) (h : n ≤ n := by exact Nat.le_refl n) : n ≤ n := h

def autoData (xs : List Nat) (i : Nat) (h : i < xs.length := by assumption) : Nat := xs[i]

end Anneal.DottedNameProtoFixture
