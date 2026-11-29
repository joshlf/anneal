-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4c tamper payload: `open` forms that make forbidden namespaces resolvable
unqualified. -/

open Lean renaming Expr → E

open Lean (Name)

open Lean in
def openIn : Nat := 0

open Std.Internal

open scoped Lean.Elab

namespace Std

def viaEnclosingNamespace := Async.block

end Std
