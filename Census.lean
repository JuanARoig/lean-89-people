import Apportion

/-!
# Apportionment population on April 1, 2020

Table 1 of the 2020 Census apportionment release. Column "officialSeats"
is used to state the proposed answer. The greedy algorithm reads only
the population column. Rows follow the source order.
-/
namespace House

structure Row where
  code : String
  name : String
  population : Nat
  officialSeats : Nat
  deriving Repr

def table : List Row := [
  ⟨"AL", "Alabama", 5030053, 7⟩,
  ⟨"AK", "Alaska", 736081, 1⟩,
  ⟨"AZ", "Arizona", 7158923, 9⟩,
  ⟨"AR", "Arkansas", 3013756, 4⟩,
  ⟨"CA", "California", 39576757, 52⟩,
  ⟨"CO", "Colorado", 5782171, 8⟩,
  ⟨"CT", "Connecticut", 3608298, 5⟩,
  ⟨"DE", "Delaware", 990837, 1⟩,
  ⟨"FL", "Florida", 21570527, 28⟩,
  ⟨"GA", "Georgia", 10725274, 14⟩,
  ⟨"HI", "Hawaii", 1460137, 2⟩,
  ⟨"ID", "Idaho", 1841377, 2⟩,
  ⟨"IL", "Illinois", 12822739, 17⟩,
  ⟨"IN", "Indiana", 6790280, 9⟩,
  ⟨"IA", "Iowa", 3192406, 4⟩,
  ⟨"KS", "Kansas", 2940865, 4⟩,
  ⟨"KY", "Kentucky", 4509342, 6⟩,
  ⟨"LA", "Louisiana", 4661468, 6⟩,
  ⟨"ME", "Maine", 1363582, 2⟩,
  ⟨"MD", "Maryland", 6185278, 8⟩,
  ⟨"MA", "Massachusetts", 7033469, 9⟩,
  ⟨"MI", "Michigan", 10084442, 13⟩,
  ⟨"MN", "Minnesota", 5709752, 8⟩,
  ⟨"MS", "Mississippi", 2963914, 4⟩,
  ⟨"MO", "Missouri", 6160281, 8⟩,
  ⟨"MT", "Montana", 1085407, 2⟩,
  ⟨"NE", "Nebraska", 1963333, 3⟩,
  ⟨"NV", "Nevada", 3108462, 4⟩,
  ⟨"NH", "New Hampshire", 1379089, 2⟩,
  ⟨"NJ", "New Jersey", 9294493, 12⟩,
  ⟨"NM", "New Mexico", 2120220, 3⟩,
  ⟨"NY", "New York", 20215751, 26⟩,
  ⟨"NC", "North Carolina", 10453948, 14⟩,
  ⟨"ND", "North Dakota", 779702, 1⟩,
  ⟨"OH", "Ohio", 11808848, 15⟩,
  ⟨"OK", "Oklahoma", 3963516, 5⟩,
  ⟨"OR", "Oregon", 4241500, 6⟩,
  ⟨"PA", "Pennsylvania", 13011844, 17⟩,
  ⟨"RI", "Rhode Island", 1098163, 2⟩,
  ⟨"SC", "South Carolina", 5124712, 7⟩,
  ⟨"SD", "South Dakota", 887770, 1⟩,
  ⟨"TN", "Tennessee", 6916897, 9⟩,
  ⟨"TX", "Texas", 29183290, 38⟩,
  ⟨"UT", "Utah", 3275252, 4⟩,
  ⟨"VT", "Vermont", 643503, 1⟩,
  ⟨"VA", "Virginia", 8654542, 11⟩,
  ⟨"WA", "Washington", 7715946, 10⟩,
  ⟨"WV", "West Virginia", 1795045, 2⟩,
  ⟨"WI", "Wisconsin", 5897473, 8⟩,
  ⟨"WY", "Wyoming", 577719, 1⟩]

theorem fifty_rows : table.length = 50 := by decide

def row (i : State) : Row := table[i.val]'(fifty_rows.symm ▸ i.isLt)
def code (i : State) := (row i).code
def census : Plan := fun i => (row i).population
def official : Plan := fun i => (row i).officialSeats - 1

def mn : State := 22
def ny : State := 31
def mt : State := 25

theorem labels : code mn = "MN" ∧ code ny = "NY" ∧ code mt = "MT" := by decide +kernel

theorem distinct_codes : (states.map code).Nodup := by decide +kernel

theorem total_population : total census = 331108434 := by decide +kernel
theorem house_size : size official = 435 := by decide +kernel

theorem seats_match_table (i : State) : seats official i = (row i).officialSeats := by
  have h : states.all (fun j => decide (seats official j = (row j).officialSeats)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i (every_state i))

theorem last_two_states :
    census mn = 5709752 ∧ seats official mn = 8 ∧
    census ny = 20215751 ∧ seats official ny = 26 := by decide +kernel

/-- A controlled change to one state's apportionment population. -/
def increase (p : Plan) (s : State) (d : Nat) : Plan :=
  fun i => if i = s then p i + d else p i

def newYork (d : Nat) := increase census ny d

theorem newYork_zero : newYork 0 = census := by
  funext i; simp [newYork, increase]

theorem newYork_only (d : Nat) (i : State) (h : i ≠ ny) : newYork d i = census i := by
  simp [newYork, increase, h]

theorem newYork_count (d : Nat) : newYork d ny = 20215751 + d := by
  simp [newYork, increase, last_two_states.2.2.1]

/-- Minnesota's eighth seat is replaced by New York's 27th. -/
def flipped : Plan := fun i =>
  if i = ny then official i + 1 else if i = mn then official i - 1 else official i

theorem flip_size : size flipped = 435 := by decide +kernel

theorem flip_counts : seats flipped ny = 27 ∧ seats flipped mn = 7 := by decide +kernel

theorem rest_unchanged (i : State) (hny : i ≠ ny) (hmn : i ≠ mn) :
    seats flipped i = seats official i := by simp [seats, flipped, hny, hmn]

end House
