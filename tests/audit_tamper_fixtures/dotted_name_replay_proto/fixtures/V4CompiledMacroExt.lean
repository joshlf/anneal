-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- V4c tamper fixture: real compiled module carrying persistent `macro` and
-- `parserExtension` entries in `.olean` `ModuleData.entries`, bypassing
-- constant-only and compiler-override-only `.olean` checks.

namespace V4CompiledMacroExt

macro "protoB2MacroExtPayload" : term => `(0)

def benign : Nat := 1

end V4CompiledMacroExt
