-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4e tamper payload: `_root_` prefixes (single and multi-layer) escaping the
namespace. -/

namespace Workspace

def _root_.Proof.viaRoot : Nat := 0

def _root_._root_.Expected.viaDoubleRoot : Nat := 1

theorem _root_.Lean.viaRoot : True := True.intro

def embedded._root_.Spec.viaEmbeddedRoot : Nat := 2

end Workspace
