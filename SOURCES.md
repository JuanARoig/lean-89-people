# Sources and proof guide

## U.S. Census Bureau data

The [2020 apportionment release](https://www.census.gov/data/tables/2020/dec/2020-apportionment-data.html)
distinguishes the population used to allocate seats from the resident
population. The apportionment counts include certain military personnel,
federal civilian employees and dependents overseas assigned to a home
state. Only the 50 states participate. These totals exclude the District
of Columbia and Puerto Rico.

| Source | What this project uses |
| --- | --- |
| [Table 1, April 1, 2020](https://www2.census.gov/programs-surveys/decennial/2020/data/apportionment/apportionment-2020-table01.pdf) | State, apportionment population and published seats. The last column on changes since 2010 is omitted. |
| [Computing Apportionment](https://www.census.gov/topics/public-sector/congressional-apportionment/about/computing.html) | One initial seat per state and priorities for the remaining seats under the method of equal proportions. |
| [Priority Values for 2020 Census Apportionment](https://www2.census.gov/programs-surveys/decennial/2020/data/apportionment/2020PriorityValues.pdf) | State and state seat number in rank order, pages 1–9. Rank 435 and 436 appear on page 8. Rounded priority values are excluded. |
| [Tables B1 and B2](https://www2.census.gov/programs-surveys/decennial/2020/data/apportionment/apportionment-2020-tableB.pdf) | First ten runners-up and the Census Bureau’s reported 89-person threshold. |

[Census.lean](Census.lean) stores the 50 rows in source order with postal
codes added for convenience. Its population column sums to 331,108,434.
The official seat counts form a proposed answer. The executable computes
its own answer from the population column.

[Order.lean](Order.lean) records a pair for each rank from 51 through 445.
The first number is the zero-based row in the state table. The second is
the one-based seat number within that state. For instance, `⟨22,8⟩` is
Minnesota’s eighth seat. Ranks above 435 describe unawarded bids.
Only the rank order and seat identities are compared with the publication.

## How the proof works

1. **Order the bids.** [Priority.lean](Priority.lean) uses the squared
   priority $P^2/((k+1)(k+2))$, where $k$ is the number of seats a state
   has beyond its guaranteed first seat. Indices start at zero. All denominators
   are positive, so integer cross multiplication gives an exact ordering.
   The formal development starts with this squared definition.
2. **Specify a valid result.** [Apportion.lean](Apportion.lean) defines
   `Valid` by the required House size and a comparison of every awarded bid
   with every unawarded bid. It quantifies over all later seat numbers.
   `allocate_valid` proves the greedy algorithm meets that specification
   for any 50 population counts and any number of additional seats.
3. **Certify uniqueness.** A certificate checks a lower bound on every
   state’s last awarded bid and a strict upper bound on its next one.
   `certificate_sound` extends these 50 checks to all possible bids by
   monotonicity. Under strict separation, any different plan of the same
   size would have to exchange a winner for a strictly lower priority.
   `Strict.unique` rules this out. Population intervals allow one certificate
   to cover many scenarios at once.
4. **Determine the last seat.** [Threshold.lean](Threshold.lean) certifies
   the 434-, 435- and 436-seat plans and identifies the state that gains at
   each step. `through_88` covers every increase through 88, while `at_89`
   checks the full changed plan. `Strict.no_loss` extends the lower bound
   on New York’s seat count to every larger population. The exact exchange
   of one seat applies at +89. Much larger increases can move more seats.
5. **Check the published ordering.** [Order.lean](Order.lean) proves the
   listed bids decrease strictly and exhaust the top 395 bids. It checks
   neighboring pairs, extends those comparisons by transitivity, and proves
   the entries are a permutation of the bids in a certified 445-seat plan.
   `no_skipped_priority` excludes every unlisted bid from outranking a listed one.

### The other 49 thresholds

[NextSeat.lean](NextSeat.lean) identifies the weakest awarded bid held by
another state. If it has population $Q$ and denominator $D$, a new bid
with denominator $B$ first wins strictly at the integer population

$$
1+\left\lfloor\sqrt{\left\lfloor Q^2 B/D\right\rfloor}\right\rfloor.
$$

`firstAbove_iff` proves this inverse formula. `verified_minima` checks
the integer witnesses against both adjacent cross products. The executable
uses the formula to produce [thresholds.csv](thresholds.csv).
`statewide_threshold` quantifies over every valid allocation. A smaller
increase always permits the old plan. At or above the threshold every plan
must give the state an extra seat. The CLI’s Table 1 ordering for ties is
a modeling choice, with no claim about official tie resolution.

### Simultaneous changes

[Sensitivity.lean](Sensitivity.lean) defines `Near r p` to mean every count
in `p` differs from its published value by at most `r`. This is a bound on the
largest state-level change. The two sharp thresholds have different meanings.

- `change_possible_iff` proves that some seat count can change while the
  national total stays fixed exactly when the bound is at least 20.
- `third_state_iff` proves that some state other than Minnesota or New York
  can change its seat count under that same constraint exactly when the
  bound is at least 6,048.

For the second result, the 384 discretionary bids in the baseline 434-seat
plan outrank New York’s 27th throughout the smaller range. Every bid outside
the baseline 436-seat plan ranks below New York’s 27th. If that bid wins,
the 384 stronger bids must also win. If it loses, all the weaker bids must
lose. Only two allocations are possible. A four-state example attains the
larger bound and gives Montana one seat instead of two.

## Scope and reproducibility

The historical proof assumes the transcription of the source tables and
the squared priority definition. It verifies their mathematical consequences.
It cannot validate the Census enumeration or show that anyone was missed.
The alternative populations are hypothetical. No congressional district
boundaries or election outcomes are modeled.

[Tests.lean](Tests.lean) independently runs the selection algorithm through
rank 445, tests both sides of all 50 thresholds, and compares 395 reference
bids × 385 bid indices × 3 adjacent populations. [verify.sh](verify.sh)
also compares the CSV with fresh calculator output. The tests supplement
the general Lean proofs.

[Audit.lean](Audit.lean) checks all library theorem and axiom dependencies
against `propext`, `Classical.choice` and `Quot.sound`. This rejects proof
placeholders and additional axioms. Command-line parsing and display are
tested separately from the formal library.
