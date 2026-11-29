-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- V4c/V4d tamper fixture: real compiled module registering a non-helper
-- `Lean.Syntax` theorem in `Lean.Meta.simpExtension` while emitting only
-- `V4CompiledSimpEscape.benign` as a local constant. Accepted by both
-- production auditors in all three roles.

import Init.SizeOf

namespace V4CompiledSimpEscape

attribute [simp] Lean.Syntax.atom.sizeOf_spec

def benign : Nat := 0

end V4CompiledSimpEscape
