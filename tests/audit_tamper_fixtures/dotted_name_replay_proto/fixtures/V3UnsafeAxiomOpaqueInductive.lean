-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/-! V3 tamper payload: `unsafe axiom`, `unsafe opaque`, and an
`unsafe inductive` family. -/

unsafe axiom badUnsafeAxiom : False

unsafe opaque badUnsafeOpaque : Nat

unsafe inductive BadUnsafeInductive where
  | mk (f : BadUnsafeInductive → Nat) : BadUnsafeInductive
