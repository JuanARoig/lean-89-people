import Threshold

/-!
# How many additional people would give a state one more seat?

Hold the other 49 populations fixed. A new bid must displace the weakest
*other* winner. For Minnesota that bid is Montana's second seat at rank
434. For every other state it is Minnesota's eighth seat at rank 435.
-/
namespace House

def rival (s : State) : Bid := if s = mn then bid census mt 0 else minnesota8

def required (s : State) := firstAbove (official s) (rival s) - census s

/-- Proposed 434-seat plan after removing the rival's marginal seat. -/
def reserve (s : State) : Plan :=
  if s = mn then (fun i => if i = mt then official i - 1 else official i) else beforeLast

theorem reserve_size (s : State) : size (reserve s) = 434 := by
  unfold reserve
  split <;> decide +kernel

theorem reserve_at (s : State) : reserve s s = official s := by
  by_cases hs : s = mn
  · subst s; decide +kernel
  · simp [reserve, beforeLast, hs]

def brackets (s i : State) : Prop :=
  (0 < official i → AtLeast (bid census i (official i - 1)) (rival s)) ∧
  AtLeast (rival s) (bid census i (reserve s i))

instance (s i : State) : Decidable (brackets s i) := by unfold brackets; infer_instance

theorem rival_bounds (s i : State) (h : i ≠ s) : brackets s i := by
  by_cases hs : s = mn
  · subst s
    have check : states.all (fun j => decide (j ≠ mn → brackets mn j)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check i (every_state i)) h
  · have check : states.all (fun j => decide (brackets ny j)) = true := by decide +kernel
    have ok := of_decide_eq_true (List.all_eq_true.mp check i (every_state i))
    have ne : ny ≠ mn := by decide
    simpa [brackets, rival, reserve, hs, ne] using ok

/-- Integer witnesses in Table 1 order. The kernel checks both sides of
each threshold. A population one below a minimum can produce an exact tie. -/
def minima : List Nat := [
  5709753, 1079042, 7238432, 3412230, 40055563,  -- AL AK AZ AR CA
  6474251, 4179111, 1079042, 21742088, 11056888,  -- CO CT DE FL GA
  1868956, 1868956, 13347009, 7238432, 3412230,  -- HI ID IL IN IA
  3412230, 4944791, 4944791, 1868956, 6474251,  -- KS KY LA ME MD
  7238432, 10293402, 6512443, 3412230, 6474251,  -- MA MI MN MS MO
  1868956, 2643102, 3412230, 1868956, 9529839,  -- MT NE NV NH NJ
  2643102, 20215840, 11056888, 1079042, 11820310,  -- NM NY NC ND OH
  4179111, 4944791, 13347009, 1868956, 5709753,  -- OK OR PA RI SC
  1079042, 7238432, 29372935, 3412230, 1079042,  -- SD TN TX UT VT
  8766177, 8002388, 1868956, 6474251, 1079042]  -- VA WA WV WI WY

def witness (s : State) : Nat := minima[s.val]'s.isLt

theorem witness_bounds (s : State) :
    AtLeast (rival s) ⟨witness s - 1, official s⟩ ∧
    Beats ⟨witness s, official s⟩ (rival s) := by
  have check : states.all (fun i => decide (
      AtLeast (rival i) ⟨witness i - 1, official i⟩ ∧
      Beats ⟨witness i, official i⟩ (rival i))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check s (every_state s))

theorem verified_minima (s : State) : firstAbove (official s) (rival s) = witness s := by
  have hi := (firstAbove_iff _ _ _).mpr (witness_bounds s).2
  have lo : ¬ firstAbove (official s) (rival s) ≤ witness s - 1 :=
    fun h => weak_iff.mp (witness_bounds s).1 ((firstAbove_iff _ _ _).mp h)
  omega

/-- In Alabama, Minnesota and South Carolina, exactly one below the
strict threshold gives equal priority to the rival. -/
theorem boundary_ties (s : State) :
    AtLeast ⟨firstAbove (official s) (rival s) - 1, official s⟩ (rival s) ↔
      s = 0 ∨ s = mn ∨ s = 39 := by
  rw [verified_minima]
  have check : states.all (fun i => decide (
      AtLeast ⟨witness i - 1, official i⟩ (rival i) ↔ i = 0 ∨ i = mn ∨ i = 39)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check s (every_state s))

theorem increase_self (s : State) (d : Nat) : increase census s d s = census s + d := by
  simp [increase]

theorem increase_other (s j : State) (d : Nat) (ne : j ≠ s) :
    increase census s d j = census j := by simp [increase, ne]

theorem contender_iff (s : State) (d : Nat) :
    Beats (bid (increase census s d) s (official s)) (rival s) ↔ required s ≤ d := by
  unfold required bid
  rw [increase_self, ← firstAbove_iff]
  omega

/-- At or below a tie, the old allocation is still admissible. -/
theorem old_still_valid {s : State} {d : Nat} (h : d < required s) :
    Valid (increase census s d) official 435 := by
  refine ⟨house_size, ?_⟩
  intro i j k l hk hl
  by_cases hj : j = s
  · subst j
    by_cases hi : i = s
    · subst i; exact dominates (Nat.le_refl _) (by omega)
    have old := (rival_bounds s i hi).1 (by omega)
    have top : AtLeast (bid (increase census s d) i k) (rival s) := by
      unfold bid
      rw [increase_other s i d hi]
      exact (dominates (Nat.le_refl _) (by omega)).trans old
    have bot : AtLeast (rival s) (bid (increase census s d) s (official s)) :=
      weak_iff.mpr (fun beats => (Nat.not_le_of_lt h) ((contender_iff s d).mp beats))
    exact top.trans (bot.trans (dominates (Nat.le_refl _) hl))
  · have hi : census i ≤ increase census s d i := by unfold increase; split <;> omega
    have result := (dominates hi (Nat.le_refl k)).trans (census_strict.2 i j k l hk hl).weak
    unfold bid
    rw [increase_other s j d hj]
    exact result

theorem gain_guaranteed {s : State} {d : Nat} {a : Plan}
    (ok : Valid (increase census s d) a 435) (enough : required s ≤ d) : official s < a s := by
  apply Nat.lt_of_not_ge
  intro missed
  have le (j : State) : a j ≤ reserve s j := by
    by_cases ne : j = s
    · subst j; rw [reserve_at]; exact missed
    apply Nat.le_of_not_lt
    intro extra
    have bound : AtLeast (rival s) (bid (increase census s d) j (reserve s j)) := by
      unfold bid
      rw [increase_other s j d ne]
      exact (rival_bounds s j ne).2
    exact strict_iff.mp (((contender_iff s d).mpr enough).atLeast bound)
      (ok.2 j s (reserve s j) (official s) extra missed)
  have sum : total a ≤ total (reserve s) := sum_mono le states
  have eq := ok.1
  have smaller := reserve_size s
  unfold size at eq smaller
  omega

/-- Exact threshold for an extra seat independent of any tie-breaking rule. -/
theorem statewide_threshold (s : State) (d : Nat) :
    (∀ a, Valid (increase census s d) a 435 → seats official s < seats a s) ↔ required s ≤ d := by
  constructor
  · intro gain
    apply Nat.le_of_not_lt
    intro small
    exact Nat.lt_irrefl _ (gain official (old_still_valid small))
  · intro enough a ok
    exact Nat.succ_lt_succ (gain_guaranteed ok enough)

theorem greedy_gain (s : State) (d : Nat) (enough : required s ≤ d) :
    seats official s < seats (allocate (increase census s d) 385) s :=
  (statewide_threshold s d).mpr enough _ (allocate_valid _ 385)

theorem ny_required : required ny = 89 := by
  have ne : ny ≠ mn := by decide
  have base : official ny = 25 := by decide +kernel
  simp [required, rival, ne, base, minimum_population, last_two_states.2.2.1]

end House
