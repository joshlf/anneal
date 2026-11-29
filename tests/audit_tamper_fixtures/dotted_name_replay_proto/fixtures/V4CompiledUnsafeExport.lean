-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- V4a tamper fixture: real compiled `export` alias pointing directly to an
-- `unsafe` stdlib definition (`Array.mapMUnsafe`), bypassing name-only alias
-- checks and kernel replay.

namespace V4CompiledUnsafeExport

export Array (mapMUnsafe)

end V4CompiledUnsafeExport
