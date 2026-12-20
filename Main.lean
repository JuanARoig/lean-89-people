import EightyNine

open House

private def usage : String :=
  "Usage\n  seats summary\n  seats table\n  seats ranks FIRST LAST\n" ++
  "  seats next STATE\n  seats ny EXTRA\n  seats add STATE N\n" ++
  "  seats remove STATE N\n  seats move FROM TO N\n\n" ++
  "Use a two-letter state code and nonnegative whole counts. Ranks range from 51 to 445.\n" ++
  "All scenarios start from the 2020 apportionment populations."

private def number (arg : String) : Except String Nat := do
  let some n := arg.toNat? | throw "Expected a nonnegative whole number."
  return n

private def stateOf (arg : String) : Except String House.State := do
  let some s := states.find? (fun i => code i == arg.toUpper)
    | throw "Use a two-letter code for one of the 50 states."
  return s

private def nextSeat (s : House.State) : String :=
  let needed := required s
  let n := census s + needed
  let r := if s = mn then "MT 2" else "MN 8"
  let below := if Beats (rival s) ⟨n-1,official s⟩ then "lower priority" else "exact tie"
  String.intercalate "\n" [
    s!"{(row s).name} | seat {seats official s + 1} against {r}",
    s!"Population {census s} | first strict win {n} | additional people {needed}",
    s!"One fewer | {below}"]

private def tabulate : String :=
  let totals := tally census 385
  let a := totals.get
  String.intercalate "\n" (["State,Population,Seats,AdditionalForGuaranteedGain"] ++
    states.map (fun s => s!"{code s},{census s},{seats a s},{required s}"))

private def ranks (lo hi : Nat) : Except String String := do
  unless 51 ≤ lo && lo ≤ hi && hi ≤ 445 do throw "Choose 51 ≤ FIRST ≤ LAST ≤ 445."
  let mut out := #["House rank | State | State seat | Status"]
  for r in [lo:hi+1] do
    let some x := published[r-51]? | throw "Missing rank."
    let status := if r ≤ 435 then "awarded" else "unawarded"
    out := out.push s!"{r} | {code x.state} | {x.number} | {status}"
  return String.intercalate "\n" out.toList

/-- Recompute from populations alone. Show a warning if the final awarded
priority is tied with the first unawarded one, regardless of the input. -/
private def scenario (p : Plan) : String :=
  let totals := tally p 384
  let before := totals.get
  let last := winner p before
  let after := give before last
  let runner := winner p after
  let tied := !(decide (Beats (next p before last) (next p after runner)))
  let changes := states.filter (fun i => after i != official i)
  let result := if changes.isEmpty then ["No seats change."]
    else changes.map (fun i => s!"{code i} | {seats official i} -> {seats after i}")
  let warning := if tied then ["Exact tie at the cutoff. This run uses Table 1 order."] else []
  String.intercalate "\n" ([
    s!"Population {total p} | House {size after}",
    s!"435 | {code last} {seats after last} | 436 | {code runner} {seats after runner + 1}"
    ] ++ warning ++ result)

private def removal (s : House.State) (n : Nat) : Except String Plan := do
  unless n < census s do throw "Leave a positive population in the source state."
  return fun i => if i = s then census i - n else census i

private def query (args : List String) : Except String String := do
  match args with
  | [] | ["summary"] =>
    return String.intercalate "\n" ["2020 Census | 50 states", scenario census, "", nextSeat ny]
  | ["table"] => return tabulate
  | ["ranks",a,b] => ranks (← number a) (← number b)
  | ["next",s] => return nextSeat (← stateOf s)
  | ["ny",n] => return scenario (newYork (← number n))
  | ["add",s,n] => return scenario (increase census (← stateOf s) (← number n))
  | ["remove",s,n] => return scenario (← removal (← stateOf s) (← number n))
  | ["move",s,t,n] =>
    let src ← stateOf s
    let dest ← stateOf t
    if src = dest then throw "Choose two different states."
    let k ← number n
    return scenario (increase (← removal src k) dest k)
  | ["--help"] | ["-h"] => return usage
  | _ => throw usage

def main (args : List String) : IO UInt32 := do
  match query args with
  | .ok out => IO.println out; return 0
  | .error msg => IO.eprintln msg; return 2
