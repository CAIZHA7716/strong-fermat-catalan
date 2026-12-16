import Dual24System
import Factor

/-! At 13 the only arithmetic implication still needed after the
height argument is limited to the indicated signed box.
The unit case for c is handled in the common classification. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Thirteen.Dual
open Fibre

variable {a : ℕ} {b c : ℤ}

theorem prim (h : Papers.signed 13 a b c) :
    Primitive (a^2) (b.natAbs^3) (c.natAbs^13) := by
  obtain ⟨ha,hb,hc,hg,he⟩ := h
  have hB := Int.natAbs_pos.mpr hb
  have hC := Int.natAbs_pos.mpr hc
  apply Factors.make_primitive (by positivity) (by positivity) (by positivity)
    ((hg.pow_left 3).pow_right 13)
  rw [← Int.natAbs_pow,← Int.natAbs_pow]
  rw [← Nat.cast_pow] at he
  omega

theorem signed_box (g : ATG.Geometric) (h : Papers.signed 13 a b c) :
    b.natAbs < 2^96 ∧ c.natAbs < 2^20 := (small_box g (prim h)).2

def ExcludedInBox : Prop :=
  ∀ (a : ℕ) (b c : ℤ), Papers.signed 13 a b c → 2≤c.natAbs →
    b.natAbs < 2^96 → c.natAbs < 2^20 → False

theorem nonunit (g : ATG.Geometric) (h : ExcludedInBox) : Papers.Nonunit13 := by
  intro a b c hs hc
  exact h a b c hs hc (signed_box g hs).1 (signed_box g hs).2

theorem classification (g : ATG.Geometric) (lit : Papers.Other) (h : ExcludedInBox) :
    Strong := from_nonunit g lit (nonunit g h)

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.signed_box
#print axioms FC.Thirteen.Dual.nonunit
#print axioms FC.Thirteen.Dual.classification
