#!/usr/bin/env bash
# Run from the repository root using the pinned Linux toolchain.
set -euo pipefail

lake build
lake test
lake env lean -DwarningAsError=true Audit.lean
for module in Priority Apportion Census Threshold NextSeat Sensitivity Order EightyNine; do
  lake env leanchecker -v "$module"
  lake env leanchecker-paranoid -v "$module"
done

# Exercise the real entry point, including rejected inputs.
cli=.lake/build/bin/seats
check_result() {
  local expected="$1" actual
  shift
  actual=$("$cli" "$@")
  if [[ "$actual" != "$expected" ]]; then
    printf 'For %s, expected "%s" and got "%s"\n' "$*" "$expected" "$actual" >&2
    return 1
  fi
}
check_invalid() {
  local status=0
  "$cli" "$@" >/dev/null 2>&1 || status=$?
  if [[ "$status" -ne 2 ]]; then
    printf 'Expected exit 2 for %s, got %s\n' "$*" "$status" >&2
    return 1
  fi
}
check_result 'Population 331108522 | House 435
435 | MN 8 | 436 | NY 27
No seats change.' ny 88
check_result 'Population 331108523 | House 435
435 | NY 27 | 436 | MN 8
MN | 8 -> 7
NY | 26 -> 27' ny 89
check_result 'Population 331108434 | House 435
435 | MN 8 | 436 | NY 27
No seats change.' move mn ny 19
check_result 'Population 331108434 | House 435
435 | NY 27 | 436 | MN 8
MN | 8 -> 7
NY | 26 -> 27' move MN NY 20
check_result 'Population 331108408 | House 435
435 | NY 27 | 436 | MN 8
MN | 8 -> 7
NY | 26 -> 27' remove MN 26
check_result 'New York | seat 27 against MN 8
Population 20215751 | first strict win 20215840 | additional people 89
One fewer | lower priority' next NY
check_result 'Florida | seat 29 against MN 8
Population 21570527 | first strict win 21742088 | additional people 171561
One fewer | lower priority' next FL
check_result 'Population 331788133 | House 435
435 | AL 8 | 436 | MN 8
Exact tie at the cutoff. This run uses Table 1 order.
AL | 7 -> 8
MN | 8 -> 7' add AL 679699
check_result 'House rank | State | State seat | Status
434 | MT | 2 | awarded
435 | MN | 8 | awarded
436 | NY | 27 | unawarded
437 | OH | 16 | unawarded' ranks 434 437
check_invalid ny -1
check_invalid ranks 50 60
check_invalid ranks 55 54
check_invalid ranks 445 446
check_invalid add DC 1
check_invalid move MN MN 1
check_invalid remove MN 5709752
check_invalid move MN NY 5709753
check_invalid add NY 1.5
check_invalid other
"$cli" table | diff -u thresholds.csv -
echo 'CLI checks passed.'

# Export the named theorems and their transitive dependencies, without the CLI.
work=$(mktemp -d .lake/apportion-check.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
mapfile -t roots < <(awk '/^theorem / {print "House." $2}' Priority.lean Apportion.lean Census.lean Threshold.lean NextSeat.lean Sensitivity.lean Order.lean)
test "${#roots[@]}" -eq 119
printf 'Checking %d theorems and their dependencies.\n' "${#roots[@]}"
lake env leanexport EightyNine -- "${roots[@]}" > "$work/proofs.jsonl"
lake env con-ron --verified "$work/proofs.jsonl"
lake env con-leche --verified "$work/proofs.jsonl"
cat > "$work/nanoda.json" <<JSON
{
  "export_file_path": "$work/proofs.jsonl",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "pp_declars": [],
  "print_success_message": true
}
JSON
lake env nanoda_bin "$work/nanoda.json"
