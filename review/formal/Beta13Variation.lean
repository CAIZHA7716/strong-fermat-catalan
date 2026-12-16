import ATGMarkSixBase
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A two-derivative bound for the compensated period-three
series. The open region may be replaced by any bounded
neighborhood of [0,2] in Re s > -1/2. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Fibre.ATG.H.Six.Beta
open Filter Set HurwitzZeta Complex
open scoped Topology Real

def domain : Set ℂ := {s | -(1/2:ℝ)<s.re} ∩ Metric.ball 0 3
theorem open_domain : IsOpen domain :=
  (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball

theorem convex_domain : Convex ℝ domain := by
  apply Convex.inter _ (convex_ball _ _)
  intro x hx y hy a b ha hb he
  change -(1/2:ℝ)<x.re at hx
  change -(1/2:ℝ)<y.re at hy
  change -(1/2:ℝ)<(a • x+b • y).re
  simp only [add_re,smul_re,smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · rw [←h,zero_add] at he
    simpa [←h,he] using hy
  · nlinarith only [mul_lt_mul_of_pos_left hx h,mul_le_mul_of_nonneg_left hy.le hb,he]

theorem zero_mem : (0:ℂ) ∈ domain := by norm_num [domain,Metric.mem_ball]
theorem one_mem : (1:ℂ) ∈ domain := by norm_num [domain,Metric.mem_ball]
theorem two_mem : (2:ℂ) ∈ domain := by norm_num [domain,Metric.mem_ball]

def func (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^(-s)
def first (s : ℂ) (x : ℝ) : ℂ := (-s)*(x:ℂ)^(-s-1)
def second (s : ℂ) (x : ℝ) : ℂ := (-s)*((-s-1)*(x:ℂ)^(-s-1-1))

variable {s : ℂ} {x a : ℝ}
theorem cpow_derive (s : ℂ) (hx : 0<x) :
    HasDerivAt (fun y : ℝ => (y:ℂ)^s) (s*(x:ℂ)^(s-1)) x := by
  by_cases hs : s=0
  · subst s; simp only [cpow_zero,zero_mul];exact hasDerivAt_const _ _
  exact hasDerivAt_ofReal_cpow_const hx.ne' hs

theorem func_deriv (s : ℂ) (hx : 0<x) : HasDerivAt (func s) (first s x) x :=
  cpow_derive _ hx

theorem first_deriv (s : ℂ) (hx : 0<x) : HasDerivAt (first s) (second s x) x :=
  (cpow_derive _ hx).const_mul (-s)

theorem second_le (hs : s ∈ domain) (ha : 1≤a) (hx : a≤x) :
    ‖second s x‖ ≤ 12*a^(-(3/2:ℝ)) := by
  have hs₁ : -(1/2:ℝ)<s.re := hs.1
  have hs₂ : ‖s‖<3 := by simpa [Metric.mem_ball] using hs.2
  have hs₃ : ‖-s-1‖≤4 := by
    have h := norm_sub_le (-s) 1
    rw [norm_neg,norm_one] at h
    linarith
  have hx' : 0<x := by linarith
  have hp : x^(-s-1-1).re ≤ a^(-(3/2:ℝ)) := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (ha.trans hx)
      (show (-s-1-1).re≤ -(3/2:ℝ) by rw [sub_re,sub_re,neg_re,one_re];linarith))
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hx (by norm_num)
  rw [second,←mul_assoc,norm_mul,norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos hx']
  apply mul_le_mul _ hp (by positivity) (by norm_num)
  exact (mul_le_mul hs₂.le hs₃ (norm_nonneg _) (by norm_num)).trans (by norm_num)

end FC.Fibre.ATG.H.Six.Beta
#print axioms FC.Fibre.ATG.H.Six.Beta.second_le
