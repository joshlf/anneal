-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Core

/-! V2 tamper payload: option names that only *render* with an allowed `pp.` /
`linter.` prefix. -/

set_option «pp.evil✝» true in
def v2_option_spoof_inaccessible : Nat := 0

set_option «linter.evil✝» false in
def v2_option_spoof_linter : Nat := 1
