import Census

/-!
# The complete public priority list

The Census Bureau prints ranks 51–445, including the first ten unawarded
bids. We check the order using populations alone. No printed decimal is
used. We also check that the entries exhaust exactly the winning bids
for a hypothetical 445-seat House, ruling out missing higher priorities.
-/
namespace House

structure Ticket where
  state : State
  number : Nat
  deriving Repr, DecidableEq

def value (p : Plan) (x : Ticket) : Bid := bid p x.state (x.number - 2)

def earlier (p : Plan) (x y : Ticket) : Prop := Beats (value p x) (value p y)

def descends (p : Plan) (x : Ticket) : List Ticket → Bool
  | [] => true
  | y :: ys => decide (Beats (value p x) (value p y)) && descends p y ys

def ordered (p : Plan) : List Ticket → Bool
  | [] => true
  | x :: xs => descends p x xs

theorem all_pairs (p : Plan) (xs : List Ticket) (h : ordered p xs = true) :
    xs.Pairwise (earlier p) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      change (decide (Beats (value p x) (value p y)) && descends p y ys) = true at h
      have both := Bool.and_eq_true _ _ |>.mp h
      have xy := of_decide_eq_true both.1
      have rest := ih both.2
      refine List.pairwise_cons.mpr ⟨?_, rest⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact xy
      · exact xy.trans ((List.pairwise_cons.mp rest).1 z hz)

theorem no_duplicate {p : Plan} {xs : List Ticket} (h : xs.Pairwise (earlier p)) : xs.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply h.imp
  intro x y he eq
  subst y
  exact strict_iff.mp he (priority_refl _)

def tickets (a : Plan) : List Ticket :=
  states.flatMap (fun i => (List.range (a i)).map (fun k => ⟨i,k+2⟩))

theorem ticket_count (a : Plan) : (tickets a).length = total a := by
  simp [tickets, List.length_flatMap, total]

theorem ticket_iff {a : Plan} {x : Ticket} :
    x ∈ tickets a ↔ 2 ≤ x.number ∧ x.number ≤ seats a x.state := by
  rcases x with ⟨s,n⟩
  simp only [tickets, List.mem_flatMap, List.mem_map, List.mem_range, Ticket.mk.injEq, seats]
  constructor
  · rintro ⟨i,_,k,h,rfl,rfl⟩
    omega
  · intro h
    exact ⟨s,every_state _,n-2,by omega,rfl,by omega⟩

theorem complete_of_count {xs ys : List Ticket} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (count : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have he : ys = [] := List.length_eq_zero_iff.mp count.symm
    rw [he]
  | cons x xs ih =>
    have mem : x ∈ ys := sub (by simp)
    obtain ⟨hx,tail⟩ := List.nodup_cons.mp nd
    have small : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => hx (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem x hy))
    have len : xs.length = (ys.erase x).length := by
      rw [List.length_erase_of_mem mem, ← count, List.length_cons]
      rfl
    exact (List.Perm.cons x (ih tail small len)).trans (List.perm_cons_erase mem).symm

/-- The pair gives the zero-based row in Census.lean and the state's
one-based seat number. The comments give House ranks and postal codes. -/
def published : List Ticket := [
  ⟨4,2⟩, ⟨42,2⟩, ⟨4,3⟩, ⟨8,2⟩, ⟨31,2⟩,  -- 51–55  CA TX CA FL NY
  ⟨42,3⟩, ⟨4,4⟩, ⟨37,2⟩, ⟨12,2⟩, ⟨4,5⟩,  -- 56–60  TX CA PA IL CA
  ⟨8,3⟩, ⟨42,4⟩, ⟨34,2⟩, ⟨31,3⟩, ⟨9,2⟩,  -- 61–65  FL TX OH NY GA
  ⟨32,2⟩, ⟨4,6⟩, ⟨21,2⟩, ⟨29,2⟩, ⟨42,5⟩,  -- 66–70  NC CA MI NJ TX
  ⟨8,4⟩, ⟨45,2⟩, ⟨4,7⟩, ⟨31,4⟩, ⟨46,2⟩,  -- 71–75  FL VA CA NY WA
  ⟨42,6⟩, ⟨37,3⟩, ⟨4,8⟩, ⟨12,3⟩, ⟨2,2⟩,  -- 76–80  TX PA CA IL AZ
  ⟨20,2⟩, ⟨41,2⟩, ⟨8,5⟩, ⟨34,3⟩, ⟨13,2⟩,  -- 81–85  MA TN FL OH IN
  ⟨4,9⟩, ⟨31,5⟩, ⟨42,7⟩, ⟨9,3⟩, ⟨19,2⟩,  -- 86–90  CA NY TX GA MD
  ⟨24,2⟩, ⟨32,3⟩, ⟨4,10⟩, ⟨48,2⟩, ⟨21,3⟩,  -- 91–95  MO NC CA WI MI
  ⟨5,2⟩, ⟨22,2⟩, ⟨8,6⟩, ⟨42,8⟩, ⟨29,3⟩,  -- 96–100  CO MN FL TX NJ
  ⟨4,11⟩, ⟨37,4⟩, ⟨12,4⟩, ⟨31,6⟩, ⟨39,2⟩,  -- 101–105  CA PA IL NY SC
  ⟨0,2⟩, ⟨45,3⟩, ⟨4,12⟩, ⟨42,9⟩, ⟨34,4⟩,  -- 106–110  AL VA CA TX OH
  ⟨8,7⟩, ⟨17,2⟩, ⟨16,2⟩, ⟨4,13⟩, ⟨46,3⟩,  -- 111–115  FL LA KY CA WA
  ⟨31,7⟩, ⟨9,4⟩, ⟨42,10⟩, ⟨32,4⟩, ⟨36,2⟩,  -- 116–120  NY GA TX NC OR
  ⟨4,14⟩, ⟨2,3⟩, ⟨21,4⟩, ⟨37,5⟩, ⟨8,8⟩,  -- 121–125  CA AZ MI PA FL
  ⟨20,3⟩, ⟨12,5⟩, ⟨41,3⟩, ⟨35,2⟩, ⟨42,11⟩,  -- 126–130  MA IL TN OK TX
  ⟨13,3⟩, ⟨4,15⟩, ⟨31,8⟩, ⟨29,4⟩, ⟨34,5⟩,  -- 131–135  IN CA NY NJ OH
  ⟨4,16⟩, ⟨6,2⟩, ⟨8,9⟩, ⟨42,12⟩, ⟨19,3⟩,  -- 136–140  CA CT FL TX MD
  ⟨24,3⟩, ⟨45,4⟩, ⟨48,3⟩, ⟨4,17⟩, ⟨9,5⟩,  -- 141–145  MO VA WI CA GA
  ⟨31,9⟩, ⟨37,6⟩, ⟨5,3⟩, ⟨12,6⟩, ⟨32,5⟩,  -- 146–150  NY PA CO IL NC
  ⟨42,13⟩, ⟨22,3⟩, ⟨43,2⟩, ⟨8,10⟩, ⟨4,18⟩,  -- 151–155  TX MN UT FL CA
  ⟨14,2⟩, ⟨21,5⟩, ⟨46,4⟩, ⟨27,2⟩, ⟨42,14⟩,  -- 156–160  IA MI WA NV TX
  ⟨34,6⟩, ⟨4,19⟩, ⟨3,2⟩, ⟨31,10⟩, ⟨23,2⟩,  -- 161–165  OH CA AR NY MS
  ⟨39,3⟩, ⟨15,2⟩, ⟨29,5⟩, ⟨2,4⟩, ⟨8,11⟩,  -- 166–170  SC KS NJ AZ FL
  ⟨0,3⟩, ⟨20,4⟩, ⟨4,20⟩, ⟨42,15⟩, ⟨37,7⟩,  -- 171–175  AL MA CA TX PA
  ⟨41,4⟩, ⟨12,7⟩, ⟨13,4⟩, ⟨9,6⟩, ⟨45,5⟩,  -- 176–180  TN IL IN GA VA
  ⟨4,21⟩, ⟨31,11⟩, ⟨32,6⟩, ⟨17,3⟩, ⟨42,16⟩,  -- 181–185  CA NY NC LA TX
  ⟨8,12⟩, ⟨4,22⟩, ⟨21,6⟩, ⟨16,3⟩, ⟨34,7⟩,  -- 186–190  FL CA MI KY OH
  ⟨19,4⟩, ⟨24,4⟩, ⟨42,17⟩, ⟨31,12⟩, ⟨4,23⟩,  -- 191–195  MD MO TX NY CA
  ⟨37,8⟩, ⟨36,3⟩, ⟨8,13⟩, ⟨46,5⟩, ⟨12,8⟩,  -- 196–200  PA OR FL WA IL
  ⟨48,4⟩, ⟨29,6⟩, ⟨4,24⟩, ⟨5,4⟩, ⟨42,18⟩,  -- 201–205  WI NJ CA CO TX
  ⟨9,7⟩, ⟨22,4⟩, ⟨31,13⟩, ⟨35,3⟩, ⟨4,25⟩,  -- 206–210  GA MN NY OK CA
  ⟨32,7⟩, ⟨2,5⟩, ⟨8,14⟩, ⟨45,6⟩, ⟨42,19⟩,  -- 211–215  NC AZ FL VA TX
  ⟨34,8⟩, ⟨20,5⟩, ⟨21,7⟩, ⟨4,26⟩, ⟨41,5⟩,  -- 216–220  OH MA MI CA TN
  ⟨37,9⟩, ⟨13,5⟩, ⟨12,9⟩, ⟨30,2⟩, ⟨31,14⟩,  -- 221–225  PA IN IL NM NY
  ⟨42,20⟩, ⟨4,27⟩, ⟨8,15⟩, ⟨39,4⟩, ⟨6,3⟩,  -- 226–230  TX CA FL SC CT
  ⟨0,4⟩, ⟨4,28⟩, ⟨29,7⟩, ⟨9,8⟩, ⟨42,21⟩,  -- 231–235  AL CA NJ GA TX
  ⟨46,6⟩, ⟨32,8⟩, ⟨31,15⟩, ⟨8,16⟩, ⟨34,9⟩,  -- 236–240  WA NC NY FL OH
  ⟨4,29⟩, ⟨26,2⟩, ⟨19,5⟩, ⟨24,5⟩, ⟨37,10⟩,  -- 241–245  CA NE MD MO PA
  ⟨42,22⟩, ⟨12,10⟩, ⟨21,8⟩, ⟨17,4⟩, ⟨4,30⟩,  -- 246–250  TX IL MI LA CA
  ⟨43,3⟩, ⟨45,7⟩, ⟨48,5⟩, ⟨8,17⟩, ⟨2,6⟩,  -- 251–255  UT VA WI FL AZ
  ⟨31,16⟩, ⟨14,3⟩, ⟨11,2⟩, ⟨16,4⟩, ⟨4,31⟩,  -- 256–260  NY IA ID KY CA
  ⟨42,23⟩, ⟨5,5⟩, ⟨20,6⟩, ⟨22,5⟩, ⟨47,2⟩,  -- 261–265  TX CO MA MN WV
  ⟨27,3⟩, ⟨9,9⟩, ⟨41,6⟩, ⟨4,32⟩, ⟨34,10⟩,  -- 266–270  NV GA TN CA OH
  ⟨42,24⟩, ⟨29,8⟩, ⟨37,11⟩, ⟨13,6⟩, ⟨8,18⟩,  -- 271–275  TX NJ PA IN FL
  ⟨32,9⟩, ⟨3,3⟩, ⟨31,17⟩, ⟨36,4⟩, ⟨12,11⟩,  -- 276–280  NC AR NY OR IL
  ⟨4,33⟩, ⟨23,3⟩, ⟨15,3⟩, ⟨42,25⟩, ⟨46,7⟩,  -- 281–285  CA MS KS TX WA
  ⟨21,9⟩, ⟨4,34⟩, ⟨8,19⟩, ⟨45,8⟩, ⟨31,18⟩,  -- 286–290  MI CA FL VA NY
  ⟨4,35⟩, ⟨39,5⟩, ⟨42,26⟩, ⟨35,4⟩, ⟨37,12⟩,  -- 291–295  CA SC TX OK PA
  ⟨9,10⟩, ⟨19,6⟩, ⟨34,11⟩, ⟨0,5⟩, ⟨24,6⟩,  -- 296–300  GA MD OH AL MO
  ⟨12,12⟩, ⟨4,36⟩, ⟨8,20⟩, ⟨2,7⟩, ⟨32,10⟩,  -- 301–305  IL CA FL AZ NC
  ⟨42,27⟩, ⟨29,9⟩, ⟨31,19⟩, ⟨20,7⟩, ⟨4,37⟩,  -- 306–310  TX NJ NY MA CA
  ⟨48,6⟩, ⟨41,7⟩, ⟨21,10⟩, ⟨42,28⟩, ⟨5,6⟩,  -- 311–315  WI TN MI TX CO
  ⟨4,38⟩, ⟨8,21⟩, ⟨13,7⟩, ⟨22,6⟩, ⟨17,5⟩,  -- 316–320  CA FL IN MN LA
  ⟨37,13⟩, ⟨6,4⟩, ⟨31,20⟩, ⟨10,2⟩, ⟨46,8⟩,  -- 321–325  PA CT NY HI WA
  ⟨4,39⟩, ⟨34,12⟩, ⟨12,13⟩, ⟨42,29⟩, ⟨9,11⟩,  -- 326–330  CA OH IL TX GA
  ⟨45,9⟩, ⟨16,5⟩, ⟨8,22⟩, ⟨4,40⟩, ⟨32,11⟩,  -- 331–335  VA KY FL CA NC
  ⟨42,30⟩, ⟨31,21⟩, ⟨29,10⟩, ⟨4,41⟩, ⟨28,2⟩,  -- 336–340  TX NY NJ CA NH
  ⟨37,14⟩, ⟨18,2⟩, ⟨21,11⟩, ⟨8,23⟩, ⟨42,31⟩,  -- 341–345  PA ME MI FL TX
  ⟨2,8⟩, ⟨19,7⟩, ⟨4,42⟩, ⟨24,7⟩, ⟨12,14⟩,  -- 346–350  AZ MD CA MO IL
  ⟨36,5⟩, ⟨43,4⟩, ⟨34,13⟩, ⟨31,22⟩, ⟨20,8⟩,  -- 351–355  OR UT OH NY MA
  ⟨39,6⟩, ⟨9,12⟩, ⟨4,43⟩, ⟨42,32⟩, ⟨41,8⟩,  -- 356–360  SC GA CA TX TN
  ⟨14,4⟩, ⟨0,6⟩, ⟨8,24⟩, ⟨45,10⟩, ⟨48,7⟩,  -- 361–365  IA AL FL VA WI
  ⟨32,12⟩, ⟨4,44⟩, ⟨46,9⟩, ⟨13,8⟩, ⟨31,23⟩,  -- 366–370  NC CA WA IN NY
  ⟨42,33⟩, ⟨37,15⟩, ⟨27,4⟩, ⟨5,7⟩, ⟨4,45⟩,  -- 371–375  TX PA NV CO CA
  ⟨35,5⟩, ⟨29,11⟩, ⟨12,15⟩, ⟨22,7⟩, ⟨8,25⟩,  -- 376–380  OK NJ IL MN FL
  ⟨21,12⟩, ⟨34,14⟩, ⟨42,34⟩, ⟨3,4⟩, ⟨4,46⟩,  -- 381–385  MI OH TX AR CA
  ⟨30,3⟩, ⟨31,24⟩, ⟨9,13⟩, ⟨23,4⟩, ⟨4,47⟩,  -- 386–390  NM NY GA MS CA
  ⟨17,6⟩, ⟨15,4⟩, ⟨8,26⟩, ⟨42,35⟩, ⟨2,9⟩,  -- 391–395  LA KS FL TX AZ
  ⟨37,16⟩, ⟨32,13⟩, ⟨4,48⟩, ⟨20,9⟩, ⟨12,16⟩,  -- 396–400  PA NC CA MA IL
  ⟨19,8⟩, ⟨31,25⟩, ⟨45,11⟩, ⟨16,6⟩, ⟨24,8⟩,  -- 401–405  MD NY VA KY MO
  ⟨42,36⟩, ⟨4,49⟩, ⟨41,9⟩, ⟨34,15⟩, ⟨8,27⟩,  -- 406–410  TX CA TN OH FL
  ⟨46,10⟩, ⟨29,12⟩, ⟨21,13⟩, ⟨6,5⟩, ⟨26,3⟩,  -- 411–415  WA NJ MI CT NE
  ⟨13,9⟩, ⟨42,37⟩, ⟨4,50⟩, ⟨9,14⟩, ⟨31,26⟩,  -- 416–420  IN TX CA GA NY
  ⟨39,7⟩, ⟨37,17⟩, ⟨48,8⟩, ⟨8,28⟩, ⟨4,51⟩,  -- 421–425  SC PA WI FL CA
  ⟨42,38⟩, ⟨12,17⟩, ⟨38,2⟩, ⟨0,7⟩, ⟨32,14⟩,  -- 426–430  TX IL RI AL NC
  ⟨36,6⟩, ⟨5,8⟩, ⟨4,52⟩, ⟨25,2⟩, ⟨22,8⟩,  -- 431–435  OR CO CA MT MN
  ⟨31,27⟩, ⟨34,16⟩, ⟨42,39⟩, ⟨8,29⟩, ⟨2,10⟩,  -- 436–440  NY OH TX FL AZ
  ⟨4,53⟩, ⟨45,12⟩, ⟨11,3⟩, ⟨21,14⟩, ⟨29,13⟩]  -- 441–445  CA VA ID MI NJ

/-- The ten runners-up, from Census Table B1, each receive one more seat. -/
def at445 : Plan := [ny,34,42,8,2,4,45,11,21,29].foldl give official

theorem plan_445 : Strict census at445 445 :=
  certify (cut := bid census 29 11) (by decide +kernel) (by decide +kernel)

theorem entries_395 : published.length = 395 := by decide +kernel

theorem published_order : published.Pairwise (earlier census) :=
  all_pairs _ _ (by decide +kernel)

theorem published_complete : published.Perm (tickets at445) := by
  apply complete_of_count (no_duplicate published_order)
  · have h : published.all (fun x => decide (2 ≤ x.number ∧ x.number ≤ seats at445 x.state)) = true :=
      by decide +kernel
    intro x hx
    exact ticket_iff.mpr (of_decide_eq_true (List.all_eq_true.mp h x hx))
  · rw [entries_395, ticket_count]
    have hs := plan_445.1
    unfold size at hs
    omega

theorem ranks_exact (i j : Nat) (hi : i < published.length) (hj : j < published.length)
    (lt : i < j) : Beats (value census published[i]) (value census published[j]) :=
  List.pairwise_iff_getElem.mp published_order i j hi hj lt

/-- Each listed priority also beats every unlisted discretionary bid,
including those for arbitrarily high seat numbers. -/
theorem no_skipped_priority (x : Ticket) (hx : x ∈ published) (j : State) (k : Nat)
    (missing : (⟨j,k+2⟩ : Ticket) ∉ published) : Beats (value census x) (bid census j k) := by
  have ax := ticket_iff.mp (published_complete.mem_iff.mp hx)
  have by' : (⟨j,k+2⟩ : Ticket) ∉ tickets at445 :=
    fun h => missing (published_complete.mem_iff.mpr h)
  rw [ticket_iff] at by'
  simp only [seats] at ax by'
  exact plan_445.2 x.state j (x.number - 2) k (by omega) (by omega)

end House
