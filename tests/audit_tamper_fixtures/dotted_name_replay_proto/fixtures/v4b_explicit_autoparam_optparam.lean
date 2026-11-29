-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4b tamper payload: explicit `autoParam` / `optParam` references. -/

def explicitAutoParam (tac : Lean.Syntax) (x : autoParam Nat tac) : Nat := x

def explicitOptParam (x : optParam Nat 3) : Nat := x

def rootedOptParam (x : _root_.optParam Nat 4) : Nat := x
