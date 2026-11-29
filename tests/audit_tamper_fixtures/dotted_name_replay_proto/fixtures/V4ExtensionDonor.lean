-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean
open Lean Meta

/-! Donor module (not audited itself): a real `simproc_decl`, whose
`Lean.Meta.Simp.simprocDeclExt` entry the harness copies into the forged module
`V4ForgedSmuggledExtensions`. That forged module imports only `Init.Core`, so
the forbidden-import check cannot catch it; only the extension entry does. -/

namespace V4ExtensionDonor

def benign (n : Nat) : Nat := n

simproc_decl donorSimproc (benign _) := fun _ => pure .continue

end V4ExtensionDonor
