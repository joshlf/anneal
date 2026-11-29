-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4a tamper payload (compiled): `export` aliases under reserved roots and of
forbidden items. -/

namespace Expected

export Nat (succ)

end Expected

namespace Workspace

export Lean (Syntax)

end Workspace
