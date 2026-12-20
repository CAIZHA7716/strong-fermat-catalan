import Basis
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/- Contiguous excerpt for the conditional proof. See excerpts.json. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace FC.Tenth
open Zsqrtd
variable {a b c t : ℕ}

theorem gaussian_fourth (z : GaussianInt) (hz : IsUnit z) : z^4=1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) z).mpr hz
  rw [norm_def] at h
  have hx : -1≤z.re ∧ z.re≤1 := by constructor <;> nlinarith [sq_nonneg z.im]
  have hy : -1≤z.im ∧ z.im≤1 := by constructor <;> nlinarith [sq_nonneg z.re]
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  apply Zsqrtd.ext <;>
    simp only [show (4:ℕ)=2+2 by decide,pow_add,pow_two,re_mul,im_mul,re_one,im_one] <;>
    generalize he : z.re = x at * <;> generalize hf : z.im = y at * <;>
    interval_cases x <;> interval_cases y <;> norm_num at h <;> norm_num

end FC.Tenth
