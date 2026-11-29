-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core
import Init.Meta
import Init.System.IO
import Std
import Std.Internal.Parsec
import Std.Async
import Std.Http

/-! V4c tamper payload: metaprogramming, I/O, async, HTTP, and umbrella library
imports. -/

def importsMarker : Nat := 0
