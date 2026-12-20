import Census

/-!
# The 89-person result

With the 49 other apportionment populations fixed, New York gets at least
27 seats in the 435-seat House exactly when it gains at least 89 people.
We first prove a comparison between two states, then lift it to the House.
-/
namespace House

def minnesota8 : Bid := ⟨5709752,6⟩
def york27 (d : Nat) : Bid := ⟨20215751+d,25⟩

theorem exact_comparison (d : Nat) :
    Beats (york27 d) minnesota8 ↔
      5709752 * 5709752 * 702 < (20215751+d) * (20215751+d) * 56 := by rfl

theorem below_by_88 : Beats minnesota8 (york27 88) := by decide
theorem above_by_89 : Beats (york27 89) minnesota8 := by decide

theorem minimum_population : firstAbove 25 minnesota8 = 20215840 := by
  have hi := (firstAbove_iff 25 20215840 minnesota8).mpr above_by_89
  have lo : ¬ firstAbove 25 minnesota8 ≤ 20215839 :=
    fun h => strict_iff.mp below_by_88 ((firstAbove_iff 25 20215839 minnesota8).mp h).weak
  omega

theorem pair_threshold (d : Nat) : Beats (york27 d) minnesota8 ↔ 89 ≤ d := by
  unfold york27
  rw [← firstAbove_iff, minimum_population]
  omega

theorem pair_no_tie (d : Nat) : Beats minnesota8 (york27 d) ↔ d ≤ 88 := by
  constructor
  · intro h
    have h' : ¬ 89 ≤ d := fun hd => strict_iff.mp h ((pair_threshold d).mpr hd).weak
    omega
  · intro h
    exact below_by_88.atLeast (dominates (Nat.add_le_add_left h _) (Nat.le_refl _))

/-- Population bounds used in several certificates. -/
theorem ny_bounds {d n : Nat} (h : d ≤ n) : Between census (newYork d) (newYork n) := by
  intro i
  by_cases he : i = ny
  · subst i; simp [newYork_count, last_two_states.2.2.1, h]
  · rw [newYork_only _ _ he, newYork_only _ _ he]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- A single certificate covers all 89 scenarios from +0 through +88. -/
theorem through_88 {d : Nat} (h : d ≤ 88) : Strict (newYork d) official 435 :=
  certificate_sound (lo := census) (hi := newYork 88) (cut := minnesota8)
    (by decide +kernel) (ny_bounds h) house_size

theorem at_89 : Strict (newYork 89) flipped 435 :=
  certify (cut := york27 89) (by decide +kernel) flip_size

theorem census_strict : Strict census official 435 := by
  rw [← newYork_zero]
  exact through_88 (Nat.zero_le _)

theorem census_unique (a : Plan) : Valid census a 435 ↔ a = official := by
  constructor
  · exact census_strict.unique
  · rintro rfl; exact census_strict.valid

theorem reproduce_435 : allocate census 385 = official :=
  census_strict.unique (allocate_valid census 385)

theorem every_state_matches (i : State) :
    seats (allocate census 385) i = (row i).officialSeats := by
  rw [reproduce_435, seats_match_table]

theorem all_unchanged {d : Nat} (h : d ≤ 88) : allocate (newYork d) 385 = official :=
  (through_88 h).unique (allocate_valid _ 385)

theorem allocation_at_89 : allocate (newYork 89) 385 = flipped :=
  at_89.unique (allocate_valid _ 385)

theorem exact_exchange :
    let a := allocate (newYork 89) 385
    seats a ny = 27 ∧ seats a mn = 7 ∧
    ∀ i, i ≠ ny → i ≠ mn → seats a i = seats (allocate census 385) i := by
  rw [allocation_at_89, reproduce_435]
  exact ⟨flip_counts.1, flip_counts.2, rest_unchanged⟩

/-- The full threshold even for arbitrarily large population increases.
It applies to every admissible outcome, including any way of resolving ties. -/
theorem threshold_for_any_allocation {d : Nat} {a : Plan} (ok : Valid (newYork d) a 435) :
    27 ≤ seats a ny ↔ 89 ≤ d := by
  by_cases h : d ≤ 88
  · rw [(through_88 h).unique ok, last_two_states.2.2.2]
    omega
  · have up : newYork 89 ny ≤ newYork d ny := by rw [newYork_count, newYork_count]; omega
    have rest (j : State) (hj : j ≠ ny) : newYork d j ≤ newYork 89 j := by
      rw [newYork_only _ _ hj, newYork_only _ _ hj]
      exact Nat.le_refl _
    have gain := at_89.no_loss ok up rest
    have count := flip_counts.1
    unfold seats at *
    omega

/-- Main result. Only New York's population changes. -/
theorem eighty_nine (d : Nat) :
    27 ≤ seats (allocate (newYork d) 385) ny ↔ 89 ≤ d :=
  threshold_for_any_allocation (allocate_valid _ 385)

theorem changed_iff (d : Nat) : allocate (newYork d) 385 ≠ official ↔ 89 ≤ d := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun h' : d ≤ 88 => h (all_unchanged h'))
  · intro h he
    have h' := (eighty_nine d).mpr h
    rw [he, last_two_states.2.2.2] at h'
    omega

/-! ## Identifying the marginal seats -/

def beforeLast : Plan := fun i => if i = mn then official i - 1 else official i

theorem first_434 {d : Nat} (h : d ≤ 89) : allocate (newYork d) 384 = beforeLast :=
  (certificate_sound (a := beforeLast) (cut := bid census mt 0) (by decide +kernel)
    (ny_bounds h) (show size beforeLast = 434 by decide +kernel)).unique (allocate_valid _ 384)

theorem first_436 : allocate census 386 = give official ny :=
  (certify (p := census) (a := give official ny) (cut := york27 0)
    (by decide +kernel) (show size (give official ny) = 436 by decide +kernel)).unique
      (allocate_valid _ 386)

def recipient (p : Plan) (n : Nat) : State := winner p (allocate p n)

theorem recipient_of_gain {p : Plan} {n : Nat} {s : State}
    (gain : allocate p n s < allocate p (n+1) s) : recipient p n = s := by
  rw [allocate_succ] at gain
  change allocate p n s < give (allocate p n) (recipient p n) s at gain
  unfold give at gain
  split at gain
  · exact Eq.symm (by assumption)
  · omega

theorem seat_435_through_88 {d : Nat} (h : d ≤ 88) : recipient (newYork d) 384 = mn := by
  apply recipient_of_gain
  rw [first_434 (Nat.le_trans h (by decide)), all_unchanged h]
  decide +kernel

theorem seat_435_at_89 : recipient (newYork 89) 384 = ny := by
  apply recipient_of_gain
  rw [first_434 (Nat.le_refl _), allocation_at_89]
  decide +kernel

theorem seats_435_and_436 : recipient census 384 = mn ∧ recipient census 385 = ny := by
  constructor
  · rw [← newYork_zero]; exact seat_435_through_88 (by decide)
  · apply recipient_of_gain
    rw [reproduce_435, first_436]
    decide +kernel

end House
