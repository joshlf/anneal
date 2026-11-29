-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

/-! V4b tamper payload (compiled, theory role): `autoParam` tactics that smuggle
a panic primitive and native evaluation. -/

namespace Anneal.DottedNameProtoFixture

def autoPanic (x : Nat := by exact panic "boom") : Nat := x

theorem autoNative (h : True := by native_decide) : True := h

end Anneal.DottedNameProtoFixture
