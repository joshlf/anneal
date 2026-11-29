-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4a/V4e tamper payload: multi-component `section A.B; end A.B` inside
`namespace Proof` keeps `currNamespace = Proof` in Lean 4.34.1, creating the
reserved-root alias `Proof.succ -> Nat.succ`, while an under-pushing scope
tracker drops `Proof` on `end A.B`. -/

namespace Proof

section A.B

end A.B

export Nat (succ)

end Proof
