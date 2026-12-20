import Priority

/-!
# A specification, a certificate, and a proved apportionment algorithm

Each state gets one seat by construction. A plan stores the number of
additional seats. It wins exactly the bids with zero-based indices below
that number. The definition of Valid quantifies over *all* later bids.
-/
namespace House

abbrev State := Fin 50
abbrev Plan := State → Nat
def states : List State := List.finRange 50

theorem every_state (s : State) : s ∈ states := List.mem_finRange s

def total (f : Plan) : Nat := (states.map f).sum
def seats (a : Plan) (i : State) : Nat := a i + 1
def size (a : Plan) : Nat := 50 + total a
def bid (p : Plan) (i : State) (k : Nat) : Bid := ⟨p i,k⟩

theorem one_guaranteed (a : Plan) (i : State) : 1 ≤ seats a i := Nat.succ_pos _

theorem total_seats (a : Plan) : total (seats a) = size a := by
  have aux (xs : List State) : (xs.map (seats a)).sum = xs.length + (xs.map a).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
      unfold seats
      omega
  exact aux states

/-- The top bids were awarded. A tie at the last place permits either outcome. -/
def Valid (p a : Plan) (house : Nat) : Prop :=
  size a = house ∧ ∀ i j k l, k < a i → a j ≤ l → AtLeast (bid p i k) (bid p j l)

/-- A strict cutoff excludes any ambiguity about who received the last seat. -/
def Strict (p a : Plan) (house : Nat) : Prop :=
  size a = house ∧ ∀ i j k l, k < a i → a j ≤ l → Beats (bid p i k) (bid p j l)

theorem Strict.valid {p a : Plan} {h : Nat} (ok : Strict p a h) : Valid p a h :=
  ⟨ok.1, fun i j k l hk hl => (ok.2 i j k l hk hl).weak⟩

/-- Compare only the last awarded and first unawarded bid of each state.
The bounds lo and hi allow one check to cover many population vectors. -/
def certificate (lo hi a : Plan) (cut : Bid) : Bool :=
  states.all (fun i => decide (
    (0 < a i → AtLeast (bid lo i (a i - 1)) cut) ∧ Beats cut (bid hi i (a i))))

def Between (lo p hi : Plan) : Prop := ∀ i, lo i ≤ p i ∧ p i ≤ hi i

theorem certificate_sound {lo hi p a : Plan} {cut : Bid} {h : Nat}
    (cert : certificate lo hi a cut = true) (bounds : Between lo p hi)
    (count : size a = h) : Strict p a h := by
  have tests (i : State) := of_decide_eq_true (List.all_eq_true.mp cert i (every_state i))
  refine ⟨count, ?_⟩
  intro i j k l hk hl
  have top : AtLeast (bid p i k) (bid lo i (a i - 1)) :=
    dominates (bounds i).1 (by omega)
  have bot : AtLeast (bid hi j (a j)) (bid p j l) := dominates (bounds j).2 hl
  exact (top.trans ((tests i).1 (by omega))).beats (((tests j).2).atLeast bot)

theorem certify {p a : Plan} {cut : Bid} {h : Nat}
    (cert : certificate p p a cut = true) (count : size a = h) : Strict p a h :=
  certificate_sound cert (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) count

theorem sum_mono {a b : Plan} (le : ∀ i, a i ≤ b i) (xs : List State) :
    (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (le x) ih

theorem sum_strict {a b : Plan} {s : State} (le : ∀ i, a i ≤ b i)
    (lt : a s < b s) {xs : List State} (mem : s ∈ xs) :
    (xs.map a).sum < (xs.map b).sum := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with he | h
    · subst x; exact Nat.add_lt_add_of_lt_of_le lt (sum_mono le xs)
    · exact Nat.add_lt_add_of_le_of_lt (le x) (ih h)

theorem offsetting_gain {a b : Plan} {s : State} (eq : size a = size b)
    (loss : b s < a s) : ∃ j, a j < b j := by
  apply Classical.byContradiction
  intro no
  have le (j : State) : b j ≤ a j := Nat.le_of_not_lt (fun h => no ⟨j,h⟩)
  have lt : total b < total a := sum_strict le loss (every_state s)
  unfold size at eq
  omega

/-- If a state strictly loses a seat in another plan, a different state
must gain one. That would reverse a strict priority comparison. -/
theorem Strict.no_loss {p q a b : Plan} {h : Nat} {s : State}
    (old : Strict p a h) (new : Valid q b h) (up : p s ≤ q s)
    (rest : ∀ j, j ≠ s → q j ≤ p j) : a s ≤ b s := by
  apply Nat.le_of_not_lt
  intro loss
  obtain ⟨j,gain⟩ := offsetting_gain (old.1.trans new.1.symm) loss
  have diff : j ≠ s := fun he => by subst j; omega
  have before := old.2 s j (b s) (a j) loss (Nat.le_refl _)
  have after := new.2 j s (a j) (b s) gain (Nat.le_refl _)
  exact strict_iff.mp before
    ((dominates (rest j diff) (Nat.le_refl _)).trans
      (after.trans (dominates up (Nat.le_refl _))))

theorem Strict.unique {p a b : Plan} {h : Nat} (ha : Strict p a h) (hb : Valid p b h) :
    b = a := by
  have le (i : State) : a i ≤ b i := ha.no_loss hb (Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  funext i
  apply Nat.le_antisymm _ (le i)
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨j,hj⟩ := offsetting_gain (hb.1.trans ha.1.symm) bad
  exact Nat.not_lt_of_le (le j) hj

/-! ## Constructive existence by awarding one seat at a time -/

def next (p a : Plan) (i : State) := bid p i (a i)

def pick (p a : Plan) (i j : State) : State :=
  if Beats (next p a j) (next p a i) then j else i

theorem pick_best (p a : Plan) (i j : State) :
    AtLeast (next p a (pick p a i j)) (next p a i) ∧
    AtLeast (next p a (pick p a i j)) (next p a j) := by
  unfold pick
  split
  · rename_i h; exact ⟨h.weak, priority_refl _⟩
  · rename_i h; exact ⟨priority_refl _, weak_iff.mpr h⟩

def winner (p a : Plan) : State := states.foldl (pick p a) 0

theorem winner_best (p a : Plan) (i : State) :
    AtLeast (next p a (winner p a)) (next p a i) := by
  have aux (xs : List State) (s i : State) (mem : i = s ∨ i ∈ xs) :
      AtLeast (next p a (xs.foldl (pick p a) s)) (next p a i) := by
    induction xs generalizing s i with
    | nil =>
      have h : i = s := by simpa using mem
      subst i; exact priority_refl _
    | cons x xs ih =>
      rw [List.foldl_cons]
      have both := ih (pick p a s x) (pick p a s x) (Or.inl rfl)
      rcases mem with eq | mem
      · subst s; exact both.trans (pick_best p a i x).1
      rcases List.mem_cons.mp mem with eq | mem
      · subst x; exact both.trans (pick_best p a s i).2
      · exact ih _ _ (.inr mem)
  exact aux states 0 i (.inr (every_state i))

def give (a : Plan) (s : State) : Plan := fun i => if i = s then a i + 1 else a i

theorem give_size (a : Plan) (s : State) : size (give a s) = size a + 1 := by
  have aux (xs : List State) (nd : xs.Nodup) (mem : s ∈ xs) :
      (xs.map (give a s)).sum = (xs.map a).sum + 1 := by
    induction xs with
    | nil => cases mem
    | cons x xs ih =>
      have hn := List.nodup_cons.mp nd
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      by_cases eq : x = s
      · subst x
        have he : xs.map (give a s) = xs.map a := by
          apply List.map_congr_left
          intro i hi
          have h : i ≠ s := fun h => hn.1 (h ▸ hi)
          simp [give, h]
        rw [he]
        simp [give, Nat.add_right_comm]
      · have hm : s ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
        rw [ih hn.2 hm]
        simp [give, eq, Nat.add_assoc]
  unfold size total
  rw [aux states (List.nodup_finRange 50) (every_state s), Nat.add_assoc]

theorem give_valid {p a : Plan} {h : Nat} (ok : Valid p a h) :
    Valid p (give a (winner p a)) (h+1) := by
  refine ⟨(give_size _ _).trans (congrArg (· + 1) ok.1), ?_⟩
  intro i j k l hk hl
  have old : a j ≤ l := by unfold give at hl; split at hl <;> omega
  by_cases won : k < a i
  · exact ok.2 i j k l won old
  unfold give at hk
  split at hk
  · rename_i he
    have eq : k = a i := by omega
    rw [eq, he]
    exact (winner_best p a j).trans (dominates (Nat.le_refl _) old)
  · omega

def start : Plan := fun _ => 0

/-- Materialize each round so that the executable reuses earlier totals. -/
def tally (p : Plan) : Nat → Vector Nat 50
  | 0 => Vector.ofFn start
  | n+1 =>
    let scores := tally p n
    let s := winner p scores.get
    Vector.ofFn (give scores.get s)

@[inline] def allocate (p : Plan) (n : Nat) : Plan := (tally p n).get

theorem materialize (a : Plan) : (Vector.ofFn a).get = a := by
  funext i
  exact Vector.getElem_ofFn i.isLt

theorem allocate_succ (p : Plan) (n : Nat) :
    allocate p (n+1) = give (allocate p n) (winner p (allocate p n)) := by
  unfold allocate
  rw [tally, materialize]

theorem allocate_valid (p : Plan) (n : Nat) : Valid p (allocate p n) (50+n) := by
  induction n with
  | zero =>
    rw [allocate, tally, materialize]
    exact ⟨by decide +kernel, fun _ _ _ _ h _ => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih => rw [allocate_succ]; exact give_valid ih

theorem Strict.computed {p a : Plan} {n : Nat} (ok : Strict p a (50+n)) :
    allocate p n = a := ok.unique (allocate_valid p n)

end House
