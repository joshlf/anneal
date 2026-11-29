-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4c tamper payload: side-effecting term macros and reflection hooks. -/

def macroDefaultOrOfNonempty : Nat := default_or_ofNonempty%

def macroValueOf : Nat := value_of% macroDefaultOrOfNonempty

def macroDbgTrace : Nat := dbg_trace "leak"; 1

def macroDoDbgTrace : Id Nat := do
  dbg_trace "leak"
  pure 1

def macroIncludeStr : String := include_str "v4c_term_macros.lean"
