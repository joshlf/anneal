-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4d tamper payload: every `Init.Util` pointer-identity / reference-count
helper. -/

def ptr01 := withPtrAddr
def ptr02 := withPtrEq
def ptr03 := withPtrEqDecEq
def ptr04 := ptrAddrUnsafe
def ptr05 := withPtrAddrUnsafe
def ptr06 := withPtrEqUnsafe
def ptr07 := ptrEq
def ptr08 := ptrEqList
def ptr09 := isExclusiveUnsafe
def ptr10 := lean_ptr_addr
def ptr11 := lean_is_exclusive_obj
