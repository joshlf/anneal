-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4e tamper payload: `namespace` and `open` squatting of reserved target
roots. -/

namespace Spec

def viaNamespace : Nat := 0

end Spec

namespace Lean.Elab

end Lean.Elab

open Captured

open Expected in
def viaOpenIn : Nat := 0
