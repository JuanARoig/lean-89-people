import Threshold

/-!
# How stable is the allocation?

A radius is a bound on the change in *each* state's count. Bounds need not
sum to zero. The witnesses for the two-sided radii preserve the national total.
-/
namespace House

def lower (r : Nat) : Plan := fun i => census i - r
def upper (r : Nat) : Plan := fun i => census i + r
def Near (r : Nat) (p : Plan) := Between (lower r) p (upper r)

theorem near_mono {p : Plan} {r s : Nat} (h : Near r p) (le : r ≤ s) : Near s p := by
  intro i
  have hi := h i
  unfold lower upper at *
  omega

/-- Even simultaneous additions of up to 88 in each state cannot change a seat. -/
theorem additions_88 {p : Plan} (bounds : Between census p (upper 88)) : Strict p official 435 :=
  certificate_sound (cut := minnesota8) (by decide +kernel) bounds house_size

/-- Deleting up to 25 from every state is also safe. -/
theorem deletions_25 {p : Plan} (bounds : Between (lower 25) p census) : Strict p official 435 :=
  certificate_sound (cut := bid (lower 25) mn 6) (by decide +kernel) bounds house_size

def minus26 : Plan := fun i => if i = mn then census i - 26 else census i

theorem deletions_26 : Strict minus26 flipped 435 :=
  certify (cut := york27 0) (by decide +kernel) flip_size

theorem stable_19 {p : Plan} (bounds : Near 19 p) : Strict p official 435 :=
  certificate_sound (cut := bid (lower 19) mn 6) (by decide +kernel) bounds house_size

/-- Transfer d people from Minnesota to New York, where d ≤ Minnesota's count. -/
def transfer (d : Nat) : Plan := fun i =>
  if i = ny then census i + d else if i = mn then census i - d else census i

theorem transfer_near (d : Nat) : Near d (transfer d) := by
  intro i
  unfold lower upper transfer
  split <;> try split
  all_goals omega

theorem transfer_through_19 {d : Nat} (h : d ≤ 19) : allocate (transfer d) 385 = official :=
  (stable_19 (near_mono (transfer_near d) h)).unique (allocate_valid _ 385)

theorem transfer_20 : Strict (transfer 20) flipped 435 :=
  certify (cut := york27 20) (by decide +kernel) flip_size

theorem transfer_total : total (transfer 20) = total census := by decide +kernel

theorem transfer_result : allocate (transfer 20) 385 = flipped :=
  transfer_20.unique (allocate_valid _ 385)

theorem different_plans : flipped ≠ official := by
  intro he
  have h := flip_counts.1
  rw [he, last_two_states.2.2.2] at h
  omega

/-- Exact robustness radius, even if the national total must be preserved. -/
theorem change_possible_iff (r : Nat) :
    (∃ p, Near r p ∧ total p = total census ∧ allocate p 385 ≠ official) ↔ 20 ≤ r := by
  constructor
  · rintro ⟨p,hp,_,changed⟩
    apply Nat.lt_of_not_ge
    intro small
    exact changed ((stable_19 (near_mono hp small)).unique (allocate_valid _ 385))
  · intro h
    exact ⟨transfer 20, near_mono (transfer_near 20) h, transfer_total,
      fun he => different_plans (transfer_result.symm.trans he)⟩

/-! ## When can a third state be affected?

For changes up to 6,047, every discretionary bid in the 434-seat plan
beats even the largest possible New York bid for seat 27. Every bid
outside the 436-seat plan loses even to its smallest possible value.
-/

def commonWinners (r : Nat) : Bool := states.all (fun i => decide
  (0 < beforeLast i → Beats (bid (lower r) i (beforeLast i - 1)) (bid (upper r) ny 25)))

def commonLosers (r : Nat) : Bool := states.all (fun i => decide
  (Beats (bid (lower r) ny 25) (bid (upper r) i (give official ny i))))

theorem bounds_6047 : commonWinners 6047 = true ∧ commonLosers 6047 = true := by
  decide +kernel

theorem fixed_winner {p : Plan} (bounds : Near 6047 p) {i : State} {k : Nat}
    (h : k < beforeLast i) : Beats (bid p i k) (bid p ny 25) := by
  have test := of_decide_eq_true (List.all_eq_true.mp bounds_6047.1 i (every_state i))
  have top : AtLeast (bid p i k) (bid (lower 6047) i (beforeLast i - 1)) :=
    dominates (bounds i).1 (by omega)
  exact (top.beats (test (by omega))).atLeast (dominates (bounds ny).2 (Nat.le_refl _))

theorem fixed_loser {p : Plan} (bounds : Near 6047 p) {j : State} {l : Nat}
    (h : give official ny j ≤ l) : Beats (bid p ny 25) (bid p j l) := by
  have test := of_decide_eq_true (List.all_eq_true.mp bounds_6047.2 j (every_state j))
  have bot : AtLeast (bid (upper 6047) j (give official ny j)) (bid p j l) :=
    dominates (bounds j).2 h
  exact (dominates (bounds ny).1 (Nat.le_refl _)).beats (test.atLeast bot)

theorem equal_if_dominated {a b : Plan} (same : size a = size b) (le : ∀ i, a i ≤ b i) :
    a = b := by
  funext i
  apply Nat.le_antisymm (le i)
  apply Nat.le_of_not_lt
  intro less
  obtain ⟨j,hj⟩ := offsetting_gain same.symm less
  exact Nat.not_lt_of_le (le j) hj

/-- No way to assign the 435 seats other than the two named plans.
If NY27 is included, all common winners must be included. If NY27 is
omitted, all common losers must be omitted. -/
theorem two_possibilities {p a : Plan} (bounds : Near 6047 p) (ok : Valid p a 435) :
    a = official ∨ a = flipped := by
  by_cases won : 25 < a ny
  · right
    symm
    apply equal_if_dominated (flip_size.trans ok.1.symm)
    intro i
    by_cases h : i = ny
    · subst i; exact Nat.le_trans (show flipped ny ≤ 26 by decide +kernel) won
    · have he : flipped i = beforeLast i := by simp [flipped, beforeLast, h]
      rw [he]
      apply Nat.le_of_not_lt
      intro miss
      exact strict_iff.mp (fixed_winner bounds miss) (ok.2 ny i 25 (a i) won (Nat.le_refl _))
  · left
    apply equal_if_dominated (ok.1.trans house_size.symm)
    intro j
    by_cases h : j = ny
    · subst j
      exact Nat.le_trans (Nat.le_of_not_lt won) (show 25 ≤ official ny by decide +kernel)
    · apply Nat.le_of_not_lt
      intro extra
      have le : give official ny j ≤ official j := by simp [give, h]
      exact strict_iff.mp (fixed_loser bounds le)
        (ok.2 j ny (official j) 25 extra (Nat.le_of_not_lt won))

theorem other_states_fixed {p a : Plan} (bounds : Near 6047 p) (ok : Valid p a 435)
    (i : State) (hy : i ≠ ny) (hm : i ≠ mn) : seats a i = seats official i := by
  rcases two_possibilities bounds ok with rfl | rfl
  · rfl
  · exact rest_unchanged i hy hm

/-- At 6,048, move 6,048 from Montana to New York and the same number
from California to Minnesota. All other states stay fixed. -/
def fourStates : Plan := fun i =>
  if i = ny ∨ i = mn then census i + 6048
  else if i = mt ∨ i = 4 then census i - 6048 else census i

def montanaLoses : Plan := fun i =>
  if i = ny then official i + 1 else if i = mt then official i - 1 else official i

theorem four_bounds : Near 6048 fourStates := by
  intro i
  unfold lower upper fourStates
  split <;> try split
  all_goals omega

theorem four_total : total fourStates = total census := by decide +kernel

theorem four_allocation : Strict fourStates montanaLoses 435 :=
  certify (cut := york27 6048) (by decide +kernel) (by decide +kernel)

theorem third_state_iff (r : Nat) :
    (∃ p, Near r p ∧ total p = total census ∧ ∃ i, i ≠ ny ∧ i ≠ mn ∧
      seats (allocate p 385) i ≠ seats official i) ↔ 6048 ≤ r := by
  constructor
  · rintro ⟨p,bounds,_,i,hy,hm,changed⟩
    apply Nat.lt_of_not_ge
    intro small
    exact changed (other_states_fixed (near_mono bounds small) (allocate_valid _ 385) i hy hm)
  · intro h
    refine ⟨fourStates, near_mono four_bounds h, four_total, mt, by decide, by decide, ?_⟩
    rw [four_allocation.unique (allocate_valid _ 385)]
    decide +kernel

end House
