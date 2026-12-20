import TailRoute
import SmallLiterature
import Assemble

/-! Conditional implication from full signed small rows and a twelve-full tail.
No specialization of the mixed or no-square assumptions is used here. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SFC3.Route
open FC FC.Multiplicity

abbrev Mixed : Prop := ∀ p q : ℕ, 4 ≤ p → 6 ≤ q → Excludes 2 p q
abbrev NoSquare : Prop := ∀ i j k : ℕ, 3 ≤ i → 3 ≤ j → 3 ≤ k → Excludes i j k

theorem small (s : SignedRows) (n : ℕ) (h7 : 7 ≤ n) (h11 : n ≤ 11) :
    Covers 2 3 n := by
  have : n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact Papers.odd_cases (by decide) s.pss (by decide +kernel)
  · exact Papers.even_cases (by decide) s.bruin8 s.reverse8
      (by decide +kernel) (by decide +kernel)
  · exact Papers.odd_cases (by decide) s.bruin9 (by decide +kernel)
  · exact Papers.even_cases (by decide) s.brown s.dahmen
      (by decide +kernel) (by decide +kernel)
  · exact Papers.eleven s.eleven

theorem cubic (s : SignedRows) (ht : Tail) (n : ℕ) (hn : 7 ≤ n) : Covers 2 3 n := by
  by_cases h : n ≤ 11
  · exact small s n hn h
  · exact tail_covers ht n (by omega)

theorem inputs (s : SignedRows) (ht : Tail) (mixed : Mixed) (noSquare : NoSquare) :
    Inputs where
  beal := noSquare
  four := by
    intro n hn
    rcases hn.eq_or_lt with rfl|h
    · exact s.bruin.covers
    · exact (mixed 4 n le_rfl (by omega)).covers
  fiveFive := s.equalFifth.excludes
  fiveSix := mixed 5 6 (by decide) le_rfl
  old := fun n h => cubic s ht n (by unfold Old23 at h; omega)
  eleven := Papers.eleven s.eleven
  thirteen := tail_covers ht 13 (by decide)
  high := fun p q hp hq => mixed p q (by omega) hq
  fiveHigh := fun q hq => mixed 5 q (by decide) (by omega)
  twentyFive := tail_covers ht 25 (by decide)
  largePrime := fun p hp _ => tail_covers ht p (by omega)

theorem strong (s : SignedRows) (ht : Tail) (mixed : Mixed) (noSquare : NoSquare) :
    Strong := strong_of_inputs (inputs s ht mixed noSquare)

end SFC3.Route

#print FC.Multiplicity.SignedRows
#print SFC3.Route.Mixed
#print SFC3.Route.NoSquare
#print FC.Strong
#check SFC3.Route.cubic
#check SFC3.Route.inputs
#check SFC3.Route.strong
#print axioms FC.strong_of_inputs
#print axioms SFC3.Route.small
#print axioms SFC3.Route.cubic
#print axioms SFC3.Route.inputs
#print axioms SFC3.Route.strong
