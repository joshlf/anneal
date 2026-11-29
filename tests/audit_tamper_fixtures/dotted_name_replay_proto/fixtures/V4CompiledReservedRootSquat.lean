-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4e tamper payload (compiled): declarations under reserved target roots, one
of them hidden behind a `_private.<module>.0` prefix. -/

def Proof.squat : Nat := 0

def Expected.squat : Nat := 1

private def Spec.hidden : Nat := 2

def Captured.useHidden : Nat := Spec.hidden
