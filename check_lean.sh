#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$ROOT_DIR/lean"
export PATH="$HOME/.elan/bin:$PATH"

cd "$LEAN_DIR"

echo "=== Lean toolchain ==="
lean --version | sed -E 's/, [a-z0-9_]+-[a-z0-9_]+-[a-z0-9._]+,/,/'

echo "=== Submission byte-size & official pre-screen scan ==="
BYTES="$(wc -c < "$ROOT_DIR/submission/Solution.lean" | tr -d ' ')"
if [ "$BYTES" -gt 2000000 ]; then
  echo "ERROR: Solution.lean ($BYTES bytes) exceeds 2,000,000 byte limit" >&2
  exit 1
fi
if ! cmp -s "$ROOT_DIR/submission/Solution.lean" "$LEAN_DIR/Solution.lean"; then
  echo "ERROR: submission/Solution.lean and lean/Solution.lean differ" >&2
  exit 1
fi
python3 -I -B - "$LEAN_DIR/Solution.lean" <<'PY'
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
code = re.sub(r"/-.*?-/", " ", text, flags=re.S)
code = re.sub(r"--[^\n]*", " ", code)
checks = [
    (r"\bsorry\b", "sorry"),
    (r"\bnative_decide\b", "native_decide"),
    (r"^[ \t]*axiom\b", "custom axiom"),
    (r"\bdebug\.skipKernelTC\b", "debug.skipKernelTC"),
    (r"\bLean\.Elab\.Command\b|\belab_rules\b|\bmacro_rules\b|@\[\s*command_elab", "custom elaborator/macro"),
    (r"\bimport\s+Challenge\b", "import Challenge"),
    (r"@\[\s*(implemented_by|extern)\b", "@[implemented_by]/@[extern]"),
]
for pat, label in checks:
    if re.search(pat, code, flags=re.M):
        sys.stderr.write(f"ERROR: Forbidden construct in Solution.lean: {label}\n")
        sys.exit(1)
print(f"Static pre-screen PASS ({len(text)} bytes; 0 sorry, 0 native_decide, 0 custom axioms, 0 forbidden directives).")
PY

echo "=== Building Solution (-DwarningAsError=true) ==="
lake build Solution

echo "=== Transitive axiom audit (#print axioms) ==="
AXIOM_OUT="$(lake env lean --stdin <<'EOF' | awk '/^'\''/{if (NR>1) print ""; printf "%s", $0; next} {sub(/^[[:space:]]+/, " "); printf "%s", $0} END{print ""}'
import Solution

#print axioms regularized_maxwell_characteristic_field_stability
#print axioms PC000761Proof.norm_velocity_sub_le
#print axioms PC000761Proof.inner_curl_eq
#print axioms PC000761Proof.l2Norm_force_sub_le
#print axioms PC000761Proof.l2Norm_currentDensity_sub_le
EOF
)"
printf "%s\n" "$AXIOM_OUT"

if printf "%s\n" "$AXIOM_OUT" | grep -Ev "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$|^'.*' does not depend on any axioms$" | grep -q .; then
  echo "ERROR: Non-standard axiom detected!" >&2
  exit 1
fi

if lake comparator --help >/dev/null 2>&1; then
  echo "=== Official lake comparator declaration-by-declaration kernel replay ==="
  TMP_CFG="$(mktemp)"
  trap 'rm -f "$TMP_CFG"' EXIT
  printf '%s\n' '{"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["regularized_maxwell_characteristic_field_stability"],"permitted_axioms":["propext","Quot.sound","Classical.choice"]}' > "$TMP_CFG"
  lake comparator --inadvisably-no-sandbox --config="$TMP_CFG"
fi

echo "=== ALL PC-761 FORMAL VERIFICATION CHECKS PASSED ==="
