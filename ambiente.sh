#!/usr/bin/env bash
# Carregar com os caminhos absolutos da raiz do toolchain e do checkout Mathlib.
set -eu
: "${TIR3_TOOLCHAIN:?diretório raiz de Lean 4.19.0}"
: "${TIR3_MATHLIB:?checkout Mathlib com cache compilada}"
export PATH="$TIR3_TOOLCHAIN/bin:$PATH"
test "$(git -C "$TIR3_MATHLIB" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lean --version | rg -q '4\.19\.0.*6caaee842e94'
export TIR3_BASE_LEAN_PATH
TIR3_BASE_LEAN_PATH="$(cd "$TIR3_MATHLIB" && lake env python3 -c 'import os; print(":".join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(":") if p))')"
