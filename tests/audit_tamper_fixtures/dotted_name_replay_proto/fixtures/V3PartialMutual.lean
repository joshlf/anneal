-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/-! V3 tamper payload: real mutually recursive `partial def` declarations (two
safe `opaque` entries paired with partial `_unsafe_rec` siblings). -/

mutual
  partial def badPartialMutA (n : Nat) : Nat := badPartialMutB (n + 1)
  partial def badPartialMutB (n : Nat) : Nat := badPartialMutA (n + 1)
end
