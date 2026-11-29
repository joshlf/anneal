-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V2 tamper payload: declaration names whose single component embeds a
separator. -/

def «Init.Evil» : Nat := 0

def «Assumptions.Spoof» : Nat := 1

def «foo._native.bar» : Nat := 2

def «a/b» : Nat := 3

def «back\\slash» : Nat := 4

def «has space» : Nat := 5
