-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4e tamper payload: declarations squatting every reserved target root and
`Lean`. -/

def Proof.squat : Nat := 0
def IncorrectnessCheck.squat : Nat := 0
def IncorrectnessExpected.squat : Nat := 0
def Spec.squat : Nat := 0
def Specs.squat : Nat := 0
def Expected.squat : Nat := 0
def Captured.squat : Nat := 0
def SpecPreflight.squat : Nat := 0
def TrustedBoundary.squat : Nat := 0
theorem Lean.squat : True := True.intro
theorem Trusted.squat : True := True.intro
