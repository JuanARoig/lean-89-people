# 89 people

[![Verify](https://github.com/JuanARoig/lean-89-people/actions/workflows/ci.yml/badge.svg)](https://github.com/JuanARoig/lean-89-people/actions/workflows/ci.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-315c83)](lean-toolchain)
[![MITNC-1.0](https://img.shields.io/badge/license-MITNC--1.0-86432c)](LICENSE)

**How close did New York come to keeping its 27th House seat in 2020?**

Minnesota’s eighth seat ranked 435th. New York’s 27th ranked 436th.
The [Census Bureau](https://www2.census.gov/programs-surveys/decennial/2020/data/apportionment/apportionment-2020-tableB.pdf)
reported that 89 additional people in New York would have changed the result.

This Lean 4 project proves that **89 is the exact minimum** when all 49
other apportionment populations stay fixed. At +88 every state keeps its
published seat count. At +89 New York gains one seat, Minnesota loses one,
and the other 48 states keep theirs.

![New York’s priority for its 27th seat passes Minnesota’s priority for its eighth between 88 and 89 additional people.](last-seat.svg)

The main theorem in [Threshold.lean](Threshold.lean) covers every nonnegative
increase, including increases large enough to win several more seats.

```lean
theorem eighty_nine (d : Nat) :
    27 ≤ seats (allocate (newYork d) 385) ny ↔ 89 ≤ d
```

Each state starts with one seat. The algorithm awards the remaining
**385** in order of priority. Lean also proves that every state’s computed
seat count matches [Census Table 1](https://www2.census.gov/programs-surveys/decennial/2020/data/apportionment/apportionment-2020-table01.pdf)
and checks all 395 published priority ranks, including the ten runners-up.

## Try it

With [Elan](https://github.com/leanprover/elan) installed, run the following
from the repository root. Lean is pinned to 4.37.1. No external Lean packages
or live data feeds are required.

```sh
lake build
lake exe seats summary
lake exe seats ny 88
lake exe seats ny 89
lake exe seats move MN NY 20
lake exe seats next FL
```

| Scenario | Seat 435 | First unawarded | NY seats | MN seats |
| --- | --- | --- | ---: | ---: |
| Published 2020 counts | MN 8 | NY 27 | 26 | 8 |
| Add 88 to NY | MN 8 | NY 27 | 26 | 8 |
| Add 89 to NY | NY 27 | MN 8 | 27 | 7 |
| Move 19 from MN to NY | MN 8 | NY 27 | 26 | 8 |
| Move 20 from MN to NY | NY 27 | MN 8 | 27 | 7 |

## Why the 89th person matters

For a state with population $P$ and $s$ seats, the priority of its next
seat is $P/\sqrt{s(s+1)}$. New York has 26 seats before its next bid and
Minnesota has seven before its eighth. Squaring the positive quantities
and clearing denominators gives an exact comparison.

$$
56(20{,}215{,}751+d)^2 > 702(5{,}709{,}752)^2
$$

| Extra people in NY | Left side minus right side | Higher priority |
| ---: | ---: | --- |
| 88 | −1,864,316,232 | Minnesota |
| 89 | +399,857,792 | New York |

The smallest winning population is **20,215,840**. The chart rounds for
display. All proof comparisons use integers.

Comparing two states alone would leave a question open. Could a third state
get the seat? The proof checks the entire set of candidates for the last
seat. It also proves that the 434-seat allocation is the same throughout
the range from +0 through +89.

## What if the changes are spread across states?

[The sensitivity proofs](Sensitivity.lean) allow simultaneous changes.
Each bound below applies to **each state individually**.

| Allowed changes | Guarantee | First counterexample |
| --- | --- | --- |
| Additions only, up to 88 per state | Every seat count stays fixed | Add 89 to NY |
| Deletions only, up to 25 per state | Every seat count stays fixed | Subtract 26 from MN |
| Either direction, up to 19 per state | Every seat count stays fixed | Move 20 from MN to NY |
| Either direction, up to 6,047 per state | Only NY and MN can change | At 6,048, Montana can lose a seat |

The last two counterexamples preserve the national population. For the
last row, move 6,048 from Montana to New York and another 6,048 from
California to Minnesota. Montana’s second seat then goes to New York.
That example involves **12,096 people in total**.

## Explore another state

[See all 50 thresholds](thresholds.csv) or use `lake exe seats next STATE`.
The number is the minimum extra population that **guarantees** a gain with
every other state fixed, regardless of how equal priorities are resolved.

| Command after `lake exe seats` | Result |
| --- | --- |
| `next NY` | 89 more for seat 27 |
| `next OH` | 11,462 more for seat 16 |
| `next FL` | 171,561 more for seat 29 |
| `ranks 430 440` | Published priorities by rank, from the available range 51–445 |
| `table` | CSV of state populations, seat counts and guaranteed gains |
| `add TX 100000` | Recompute all 435 seats after an addition |
| `remove MN 26` | Recompute after a reduction |
| `move MN NY 20` | Reassign people while preserving the national total |

One below the guaranteed threshold, Alabama, Minnesota and South Carolina
produce exact ties. The calculator flags cutoff ties and uses Table 1 order
for a reproducible example. The New York result is strict on both sides.

## Verify the proofs

```sh
lake test
bash verify.sh
```

The full Linux check builds from source, tests the calculator, audits axiom
dependencies and replays the library with `leanchecker` and
`leanchecker-paranoid`. It then exports **119 named theorems** and their
dependencies for `con-ron`, `con-leche` and `nanoda_bin`.
[GitHub Actions](https://github.com/JuanARoig/lean-89-people/actions/workflows/ci.yml)
runs the same script.

[Sources and proof guide](SOURCES.md) explains the data, the distinction
between resident and apportionment populations, and exactly what Lean verifies.

## License

Copyright © 2026 Juan Andres Roig. The original project material uses the
[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE), a source-available license with
an exclusion for Anthropic and related parties. See the
[original template](https://github.com/the-shop/mitnc). The Census Bureau
is the source of the official data.
