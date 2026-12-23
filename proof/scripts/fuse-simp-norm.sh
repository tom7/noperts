#!/usr/bin/env bash
set -euo pipefail

apply=0
root="."

for arg in "$@"; do
  case "$arg" in
    --apply) apply=1 ;;
    -h|--help)
      echo "Usage: $0 [--apply] [directory]"
      echo "  (default)  Dry run: print matching lines with proposed rewrites"
      echo "  --apply    Rewrite matching .lean files in place"
      exit 0
      ;;
    *) root="${arg%/}" ;;
  esac
done

# Match (using ERE):
#   (^|[^[:alnum:]_])        start of line or non-identifier char (captured as \1)
#   simp[[:space:]]+         exact `simp` keyword (excludes `dsimp`, `simp_all`, `simp?`, etc.)
#   (only[[:space:]]+)?      optional `only`
#   (\[[^]]*\])              captured `[...]` list (captured as \3)
#   [[:space:]]*(<;>|;)[[:space:]]*   either `<;>` or `;`
#   (try[[:space:]]+)?       optional `try`
#   norm_num([^[:alnum:]_]|$) exact `norm_num` (trailing char captured as \6)
#
# Guard `/norm_num[[:space:]]*\[/!` stands in for the Perl negative lookahead,
# skipping lines where `norm_num [...]` appears so we don't produce `norm_num [a] [b]`.

sed_expr='/norm_num[[:space:]]*\[/! { s/(^|[^[:alnum:]_])simp[[:space:]]+(only[[:space:]]+)?(\[[^]]*\])[[:space:]]*(<;>|;)[[:space:]]*(try[[:space:]]+)?norm_num([^[:alnum:]_]|$)/\1norm_num \3\6/g'

if [[ "$apply" -eq 1 ]]; then
  find "$root" \( -name '.lake' -o -name '.git' \) -prune -o \
    -type f -path "$root/*/*.lean" -print0 |
    xargs -0 -r sed -i -E "$sed_expr }"
else
  while IFS= read -r -d '' file; do
    out="$(sed -n -E "${sed_expr}p }" "$file")"
    if [[ -n "$out" ]]; then
      echo "=== $file ==="
      echo "$out"
    fi
  done < <(
    find "$root" \( -name '.lake' -o -name '.git' \) -prune -o \
      -type f -path "$root/*/*.lean" -print0
  )
fi
