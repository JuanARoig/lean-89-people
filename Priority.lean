import Init

/-!
# Exact Huntington–Hill priorities

After each state gets one seat, its bid with index k competes for seat k+2.
Its priority is p / √((k+1)(k+2)). All priorities are nonnegative, so it
suffices to order their squares. Cross products use unbounded naturals.
-/
namespace House

structure Bid where
  people : Nat
  index : Nat
  deriving Repr, DecidableEq

def den (k : Nat) := (k + 1) * (k + 2)
def sq (x : Bid) := x.people * x.people

def AtLeast (x y : Bid) : Prop := sq y * den x.index ≤ sq x * den y.index
def Beats (x y : Bid) : Prop := sq y * den x.index < sq x * den y.index

instance (x y : Bid) : Decidable (AtLeast x y) :=
  inferInstanceAs (Decidable (sq y * den x.index ≤ sq x * den y.index))
instance (x y : Bid) : Decidable (Beats x y) :=
  inferInstanceAs (Decidable (sq y * den x.index < sq x * den y.index))

theorem den_pos (k : Nat) : 0 < den k :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem den_mono {i j : Nat} (h : i ≤ j) : den i ≤ den j :=
  Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.add_le_add_right h 2)

theorem priority_refl (x : Bid) : AtLeast x x := Nat.le_refl _

theorem Beats.weak {x y : Bid} (h : Beats x y) : AtLeast x y := Nat.le_of_lt h

theorem weak_iff {x y : Bid} : AtLeast x y ↔ ¬ Beats y x := by
  unfold AtLeast Beats
  omega

theorem strict_iff {x y : Bid} : Beats x y ↔ ¬ AtLeast y x := by
  unfold AtLeast Beats
  omega

theorem AtLeast.trans {x y z : Bid} (h : AtLeast x y) (g : AtLeast y z) :
    AtLeast x z := by
  unfold AtLeast at *
  apply Nat.le_of_mul_le_mul_left _ (den_pos y.index)
  calc
    _ = (sq z * den y.index) * den x.index := by ac_rfl
    _ ≤ (sq y * den z.index) * den x.index := Nat.mul_le_mul_right _ g
    _ = (sq y * den x.index) * den z.index := by ac_rfl
    _ ≤ (sq x * den y.index) * den z.index := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem AtLeast.beats {x y z : Bid} (h : AtLeast x y) (g : Beats y z) : Beats x z :=
  strict_iff.mpr (fun bad => strict_iff.mp g (bad.trans h))

theorem Beats.atLeast {x y z : Bid} (h : Beats x y) (g : AtLeast y z) : Beats x z :=
  strict_iff.mpr (fun bad => strict_iff.mp h (g.trans bad))

theorem Beats.trans {x y z : Bid} (h : Beats x y) (g : Beats y z) : Beats x z :=
  h.atLeast g.weak

theorem dominates {p q i j : Nat} (hp : q ≤ p) (hk : i ≤ j) :
    AtLeast ⟨p,i⟩ ⟨q,j⟩ := Nat.mul_le_mul (Nat.mul_le_mul hp hp) (den_mono hk)

theorem later_is_lower {p i j : Nat} (hp : 0 < p) (h : i < j) :
    Beats ⟨p,i⟩ ⟨p,j⟩ := by
  have hd : den i < den j := Nat.mul_lt_mul_of_lt_of_le
    (Nat.add_lt_add_right h 1) (Nat.add_le_add_right (Nat.le_of_lt h) 2) (Nat.succ_pos _)
  exact Nat.mul_lt_mul_of_pos_left hd (Nat.mul_pos hp hp)

/-- Least integer population that *strictly* beats a fixed bid at index k. -/
def firstAbove (k : Nat) (ref : Bid) : Nat :=
  Nat.sqrt (sq ref * den k / den ref.index) + 1

theorem sqrt_lt_iff {n p : Nat} : Nat.sqrt n < p ↔ n < p * p := by
  constructor
  · intro h
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt n) (Nat.mul_le_mul h h)
  · intro h
    apply Nat.lt_of_not_ge
    intro bad
    exact Nat.not_le_of_lt h (Nat.le_trans (Nat.mul_le_mul bad bad) (Nat.sqrt_le n))

theorem firstAbove_iff (k p : Nat) (ref : Bid) :
    firstAbove k ref ≤ p ↔ Beats ⟨p,k⟩ ref := by
  change Nat.sqrt (sq ref * den k / den ref.index) < p ↔
    sq ref * den k < p * p * den ref.index
  rw [sqrt_lt_iff, Nat.div_lt_iff_lt_mul (den_pos ref.index)]

theorem firstAbove_sharp (k : Nat) (ref : Bid) :
    Beats ⟨firstAbove k ref,k⟩ ref ∧ ¬ Beats ⟨firstAbove k ref - 1,k⟩ ref := by
  rw [← firstAbove_iff, ← firstAbove_iff]
  unfold firstAbove
  omega

end House
