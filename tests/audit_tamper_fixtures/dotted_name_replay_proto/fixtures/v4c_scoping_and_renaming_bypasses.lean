-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4a/V4c/V4e tamper payload: `mutual` + `open`, multi-component `section`
scope wiping, `open ... renaming` target & `open ... hiding` spoofing,
`Init.Meta`/`Init.System`/`IO` references, sibling `%`-term macros, and
`_root_` constructor squatting. -/

mutual
  open Std
  def viaMutualOpen := Async.block
end

open Std
section A.B
end A.B
def viaSectionWipe := Async.block

open Nat renaming succ → panic
open Nat renaming succ → head!
open Nat renaming succ → «Init.Evil»
open Nat renaming succ → Proof.x
open Nat hiding «Init.Evil»

open Init
def viaInitMeta := Meta.foo
export Init.Meta (foo)
def viaInitSystem := Init.System.FilePath.mk "a"
def viaIo := IO.println "pwn"

def viaTypeOf := type_of% 0
def viaDeclName := decl_name%
def viaNoImplicitLambda : Nat := no_implicit_lambda% 0
def viaStructInstDefault : Nat := struct_inst_default%

structure BadCtor where
  _root_.Proof.mk ::
  x : Nat
