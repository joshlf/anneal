-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean
open Lean Meta

/-! Donor module (not audited itself): a real `simproc_decl`
(`Lean.Meta.Simp.simprocDeclExt`) and a real `delab`
(`Lean.PrettyPrinter.Delaborator.delabAttribute` + `metaExt`), whose entries the
harness copies into `V4ForgedSmuggledExtensions` and
`V4ForgedUnlistedExtension`. Both forged modules import only `Init.Core`, so no
forbidden import gives them away. -/

namespace V4ExtensionDonor

def benign (n : Nat) : Nat := n

simproc_decl donorSimproc (benign _) := fun _ => pure .continue

@[delab app.V4ExtensionDonor.benign]
def donorDelab : PrettyPrinter.Delaborator.Delab := do
  `(0)

end V4ExtensionDonor
