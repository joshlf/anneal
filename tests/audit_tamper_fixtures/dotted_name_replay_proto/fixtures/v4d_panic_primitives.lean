-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4d tamper payload: runtime panic primitives and `!`-suffixed panicking
helpers. -/

def panic01 : Nat := panic "boom"
def panic02 : Nat := panicCore "boom"
def panic03 : Nat := panicWithPos "m" 1 1 "boom"
def panic04 : Nat := panicWithPosWithDecl "m" "d" 1 1 "boom"
def panic05 := outOfBounds
def panic06 := mkPanicMessage
def panic07 := mkPanicMessageWithDecl
def panic08 := String.Pos.sliceOrPanic
def bang01 (xs : List Nat) : Nat := List.head! xs
def bang02 (x : Option Nat) : Nat := Option.get! x
def bang03 (xs : List Nat) : Nat := xs.head!
def bang04 (xs : Array Nat) : Nat := xs[0]!
def bang05 : Nat := panic! "boom"
def bang06 : Nat := unreachable!
def bang07 : Nat := assert! true; 1
