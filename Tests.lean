import EightyNine

open House

private def checkEq {α : Type} [DecidableEq α] [Repr α]
    (label : String) (got expected : α) : IO Unit := do
  unless got = expected do
    throw <| IO.userError s!"{label} got {repr got}, expected {repr expected}"

private def checkPlan (label : String) (p expected : Plan) : IO Unit := do
  let a := tally p 385
  checkEq label (size a.get) 435
  for i in states do
    checkEq s!"{label} {code i}" (a.get i) (expected i)

/-- Independently run the winner selection in each round. The published
list is used only to check the actual winner and seat number afterward. -/
private def replay : IO Unit := do
  let mut results := Vector.ofFn start
  let mut rank := 50
  for x in published do
    rank := rank + 1
    let s := winner census results.get
    checkEq s!"rank {rank}" (code s) (code x.state)
    checkEq s!"seat {rank}" (results.get s + 2) x.number
    let win := next census results.get s
    for i in states do
      if i != s then
        checkEq s!"strict comparison {rank} {code i}"
          (decide (Beats win (next census results.get i))) true
    results := Vector.ofFn (give results.get s)
    if rank == 435 then
      for j in states do
        checkEq s!"official seats {code j}" (results.get j + 1) (row j).officialSeats
  checkEq "last rank" rank 445
  checkEq "last vector" results (Vector.ofFn at445)
  IO.println "Replayed 395 published ranks and matched the official 50-state allocation."

/-- Against every printed priority, try every possible incremental bid
index in a 435-seat House. Compare the inverse square-root calculation
at adjacent integer populations with direct cross multiplication. -/
private def inverseTests : IO Unit := do
  let mut tried := 0
  for x in published do
    let ref := value census x
    for k in [:385] do
      let n := firstAbove k ref
      for p in [n-1,n,n+1] do
        let left := p*p*((x.number-1)*x.number)
        let right := census x.state * census x.state * ((k+1)*(k+2))
        unless decide (right < left) == decide (n ≤ p) do
          throw <| IO.userError s!"Bad inverse at {code x.state} seat {x.number}, {k}, {p}"
        tried := tried + 1
  checkEq "number of inverse tests" tried (395*385*3)
  IO.println s!"Passed {tried} integer boundary comparisons."

private def thresholdTests : IO Unit := do
  let mut ties := #[]
  for s in states do
    let k := required s
    checkEq s!"verified minimum {code s}" (census s + k) (witness s)
    let p := increase census s k
    let result := tally p 385
    checkEq s!"first strict gain {code s}" (result.get s) (official s + 1)
    checkEq s!"house size {code s}" (size result.get) 435
    let q := increase census s (k-1)
    let oneLess := tally q 385
    let contender := bid q s (official s)
    if Beats (rival s) contender then
      checkEq s!"one fewer {code s}" oneLess (Vector.ofFn official)
    else
      checkEq "equal cross products" (sq contender * den (rival s).index)
        (sq (rival s) * den contender.index)
      ties := ties.push (code s)
      -- In the executable, the earlier row wins equal bids.
      let other := if s == mn then House.mt else mn
      checkEq "deterministic tie" (decide (official s < oneLess.get s)) (decide (s < other))
  checkEq "tie states" ties #["AL","MN","SC"]
  checkEq "Florida" (required 8) 171561
  checkEq "New York" (required ny) 89
  IO.println "Checked both sides of all 50 gain thresholds, including three exact ties."

private def scenarios : IO Unit := do
  for n in [:89] do
    checkPlan s!"NY +{n}" (newYork n) official
  checkPlan "NY +89" (newYork 89) flipped
  for n in [:20] do
    checkPlan s!"transfer {n}" (transfer n) official
  checkPlan "transfer 20" (transfer 20) flipped
  checkPlan "remove 25" (fun i => if i = mn then census i - 25 else census i) official
  checkPlan "remove 26" minus26 flipped
  checkPlan "four states" fourStates montanaLoses
  checkEq "national count" (total census) 331108434
  checkEq "transfer count" (total (transfer 20)) (total census)
  checkEq "four-state count" (total fourStates) (total census)
  for n in [89,90,1000,100000,10000000,100000000000000000000] do
    let a := tally (newYork n) 385
    checkEq "large counts" (decide (27 ≤ seats a.get ny)) true
    checkEq "large counts conserve seats" (size a.get) 435
  IO.println "All allocation scenarios passed."

def main : IO Unit := do
  replay
  inverseTests
  thresholdTests
  scenarios
