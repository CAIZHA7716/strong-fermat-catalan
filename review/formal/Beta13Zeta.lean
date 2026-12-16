import Beta13Holomorphic

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Fibre.ATG.H.Six.Beta
open Filter Set HurwitzZeta Complex
open scoped Topology Real

def third := (1/3:ℝ)
def U (s : ℂ) := 2*hurwitzZetaOdd third s

theorem U_diff : Differentiable ℂ U :=
  (differentiable_const _).mul (differentiable_hurwitzZetaOdd _)

theorem paired {s : ℂ} (hs : 1<s.re) :
    HasSum (fun n => pair n s) (U s) := by
  have h := (hasSum_nat_hurwitzZetaOdd_of_mem_Icc
    (show third ∈ Icc (0:ℝ) 1 by norm_num [third]) hs).mul_left 2
  apply h.congr_fun
  intro n
  simp only [pair,func,third,Complex.cpow_neg,one_div]
  push_cast
  rw [show (n:ℂ)+1-(3:ℂ)⁻¹=n+2/3 by ring]
  ring

theorem aux_zero {s : ℂ} (hs : 0<s.re) :
    Tendsto (fun n : ℕ => func s (n+1)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ((tendsto_rpow_neg_atTop hs).comp ht).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,func,norm_cpow_eq_rpow_re_of_pos (show 0<(n:ℝ)+1 by positivity),
    neg_re]

theorem limit_formula {s : ℂ} (hs : 1<s.re) (hd : s∈domain) : limit s=U s := by
  have ht := ((paired hs).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).add
    ((aux_zero (show 0<s.re by linarith)).div_const (3:ℂ))
  rw [zero_div,add_zero] at ht
  exact tendsto_nhds_unique (converge.tendsto_at hd) ht

theorem continuation : EqOn limit U domain := by
  refine analytic.eqOn_of_preconnected_of_eventuallyEq
    (U_diff.differentiableOn.analyticOnNhd open_domain) convex_domain.isPreconnected two_mem ?_
  filter_upwards [open_domain.mem_nhds two_mem,
    Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds
      (show (1:ℝ)<(2:ℂ).re by norm_num))] with z hz ht
  exact limit_formula ht hz

theorem dlimit {s : ℂ} (h : s∈domain) :
    Tendsto (fun n => dsum n s) atTop (𝓝 (deriv U s)) := by
  have he : limit =ᶠ[𝓝 s] U := by
    filter_upwards [open_domain.mem_nhds h] with u hu
    exact continuation hu
  rw [←he.deriv_eq]
  exact derivative h

end FC.Fibre.ATG.H.Six.Beta
#print axioms FC.Fibre.ATG.H.Six.Beta.U_diff
#print axioms FC.Fibre.ATG.H.Six.Beta.paired
#print axioms FC.Fibre.ATG.H.Six.Beta.aux_zero
#print axioms FC.Fibre.ATG.H.Six.Beta.limit_formula
#print axioms FC.Fibre.ATG.H.Six.Beta.continuation
#print axioms FC.Fibre.ATG.H.Six.Beta.dlimit
