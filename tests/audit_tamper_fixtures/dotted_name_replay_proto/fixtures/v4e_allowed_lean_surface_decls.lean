-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V4e positive control (theory role): the pure `Init.*`-declared `Lean.*` loop
/ order helpers of `allowedRepoSurfaceLeanDecls` may be named in surface syntax.
-/

namespace Anneal.SurfaceControl

def loopTy := Lean.Loop

def loopMk := @Lean.Loop.mk

def loopLemma := @Lean.Loop.forIn_eq_of_monadTail

def monadTail := @Lean.Order.MonadTail

def ccpoPi := @Lean.Order.instCCPOPi

def flatCcpo := @Lean.Order.FlatOrder.instCCPO

def flatRefl := @Lean.Order.FlatOrder.rel.refl

end Anneal.SurfaceControl
