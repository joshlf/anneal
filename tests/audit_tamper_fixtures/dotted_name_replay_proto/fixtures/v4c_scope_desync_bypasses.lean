-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- V4c/V4e tamper fixture: unbalanced, mismatched, and cross-boundary `end`
-- commands attempting to desynchronize scope tracking and wipe an enclosing
-- `open Std`, plus `attribute [simp]` on an unsafe stdlib definition (accepted
-- by production `preflight`).

open Std
end
def afterRootEnd := Async.block

namespace ScopeA
open Std
end Bogus
def afterMismatchEnd := Async.block
end ScopeA

namespace ScopeB
open Std
section InnerB
end ScopeB.InnerB
def afterCrossBoundaryEnd := Async.block
end InnerB
end ScopeB

attribute [simp] Array.mapMUnsafe
