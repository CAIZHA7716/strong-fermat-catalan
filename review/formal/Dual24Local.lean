import Dual24LocalZero
import Dual24LocalPoles
import Dual24Map

/-! Interface with the signed polynomial of the C cover. -/
set_option autoImplicit false
noncomputable section
namespace FC.Dual24Local
open Jet Thirteen.Dual
variable {K : Type} [Field K] [CharZero K] {U : K} {C : ℕ} {t : ℤ}

theorem from_fiber (hc : 0<C) (f : fiber (t:K) (C:K) U) :
    Poles.fibre ((parameter U)^2) (((t:ℚ)/C:ℚ):K) ∧ U^3*(parameter U+1)=parameter U-1 := by
  have hn : (C:K)≠0 := by exact_mod_cast hc.ne'
  have he := f.to_relation hn
  have hx := f.parameter_eq hn
  unfold relation at he
  constructor
  · rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    unfold Poles.fibre
    field_simp
    linear_combination he
  linear_combination -hx

theorem from_unit_fiber {u : K} (f : fiber u 1 U) :
    Poles.fibre ((parameter U)^2) u ∧ U^3*(parameter U+1)=parameter U-1 := by
  have he := f.to_relation one_ne_zero
  have hx := f.parameter_eq one_ne_zero
  unfold relation at he
  constructor
  · unfold Poles.fibre
    linear_combination he
  linear_combination -hx

end FC.Dual24Local
#print axioms FC.Dual24Local.from_fiber
#print axioms FC.Dual24Local.from_unit_fiber
#print axioms FC.Dual24Local.at_poles
#print axioms FC.Dual24Local.at_two
#print axioms FC.Dual24Local.at_three
#print axioms FC.Dual24Local.at_other
