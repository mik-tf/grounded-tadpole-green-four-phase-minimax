#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
SRC="$DIR/certify_tadpole_minimax.c"
FLAGS="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin"

BIN_O0="$DIR/certify_o0"
BIN_O2="$DIR/certify_o2"
BIN_UB="$DIR/certify_ubsan"

gcc $FLAGS -O0 "$SRC" -o "$BIN_O0"
gcc $FLAGS -O2 "$SRC" -o "$BIN_O2"
gcc $FLAGS -O2 -fsanitize=undefined -fno-sanitize-recover=all "$SRC" -o "$BIN_UB"

OUT_O0="$("$BIN_O0")"
OUT_O2="$("$BIN_O2")"
OUT_UB="$("$BIN_UB")"

SHA_O0="$(printf '%s\n' "$OUT_O0" | sha256sum | awk '{print $1}')"
SHA_O2="$(printf '%s\n' "$OUT_O2" | sha256sum | awk '{print $1}')"
SHA_UB="$(printf '%s\n' "$OUT_UB" | sha256sum | awk '{print $1}')"

if [ "$SHA_O0" != "$SHA_O2" ] || [ "$SHA_O0" != "$SHA_UB" ]; then
  echo "ERROR: compiler parity mismatch across O0, O2, and UBSan ($SHA_O0 vs $SHA_O2 vs $SHA_UB)" >&2
  exit 1
fi

FMA_O0="$({ objdump -d "$BIN_O0" | grep -E -i '\bv?fn?m(add|sub)' || true; } | wc -l)"
FMA_O2="$({ objdump -d "$BIN_O2" | grep -E -i '\bv?fn?m(add|sub)' || true; } | wc -l)"
if [ "$FMA_O0" -ne 0 ] || [ "$FMA_O2" -ne 0 ]; then
  echo "ERROR: nonzero FMA instructions ($FMA_O0, $FMA_O2)" >&2
  exit 1
fi

SELF_OUT="$("$BIN_O2" --selftest)"

printf '%s\n' "$OUT_O2"
printf 'C99Parity: -O0 == -O2 == UBSan (SHA-256=%s)\n' "$SHA_O2"
printf 'FMA=0 (O0=%s, O2=%s)\n' "$FMA_O0" "$FMA_O2"
printf '%s\n' "$SELF_OUT"

rm -f "$BIN_O0" "$BIN_O2" "$BIN_UB"
