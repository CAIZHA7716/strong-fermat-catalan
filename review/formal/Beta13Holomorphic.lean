import Beta13Block

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Fibre.ATG.H.Six.Beta
open Filter Set HurwitzZeta Complex
open scoped Topology Real

def df (s : ℂ) (x : ℝ) := -func s x * (Real.log x:ℂ)
def dpair (n : ℕ) (s : ℂ) := df s (n+1/3)-df s (n+2/3)
def dsum (n : ℕ) (s : ℂ) := (∑ i ∈ Finset.range (n+2), dpair i s)+df s (n+1)/3

theorem diff (s : ℂ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (fun t : ℂ => func t x) (df s x) s := by
  have he : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h := (hasDerivAt_id' s).neg.const_cpow (c:=(x:ℂ)) (Or.inl he)
  simpa [df,func,Complex.ofReal_log hx.le] using h

theorem diff_pair (i : ℕ) (s : ℂ) : HasDerivAt (pair i) (dpair i s) s :=
  (diff s (show (0:ℝ) < i+1/3 by positivity)).sub (diff s (show (0:ℝ) < i+2/3 by positivity))

theorem diff_sum (n : ℕ) (s : ℂ) : HasDerivAt (partialSum n) (dsum n s) s :=
  (HasDerivAt.fun_sum (u:=Finset.range (n+2)) (fun i _ => diff_pair i s)).add
    ((diff s (show (0:ℝ)<n+1 by positivity)).div_const 3)

theorem differentiable_sum :
    ∀ᶠ n in atTop, DifferentiableOn ℂ (partialSum n) domain :=
  Eventually.of_forall fun n s _ => (diff_sum n s).differentiableAt.differentiableWithinAt

def limit (s : ℂ) := (∑' n, inc n s)+partialSum 0 s

theorem converge : TendstoLocallyUniformlyOn partialSum limit atTop domain := by
  have ht : TendstoUniformlyOn (fun _ : ℕ => partialSum 0) (partialSum 0) atTop domain := by
    intro u hu
    exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu
  have h := (tendstoUniformlyOn_tsum_nat inc_summable inc_bound).add ht
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  refine h.congr (Eventually.of_forall fun n s _ => ?_)
  change (∑ i ∈ Finset.range n, (partialSum (i+1) s-partialSum i s))+partialSum 0 s=partialSum n s
  rw [Finset.sum_range_sub (fun i => partialSum i s),sub_add_cancel]

theorem analytic : AnalyticOnNhd ℂ limit domain :=
  (converge.differentiableOn differentiable_sum open_domain).analyticOnNhd open_domain

theorem derivative {s : ℂ} (h : s∈domain) :
    Tendsto (fun n => dsum n s) atTop (𝓝 (deriv limit s)) := by
  have hh := (converge.deriv differentiable_sum open_domain).tendsto_at h
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  exact (diff_sum n s).deriv

end FC.Fibre.ATG.H.Six.Beta
#print axioms FC.Fibre.ATG.H.Six.Beta.diff
#print axioms FC.Fibre.ATG.H.Six.Beta.diff_pair
#print axioms FC.Fibre.ATG.H.Six.Beta.diff_sum
#print axioms FC.Fibre.ATG.H.Six.Beta.differentiable_sum
#print axioms FC.Fibre.ATG.H.Six.Beta.converge
#print axioms FC.Fibre.ATG.H.Six.Beta.analytic
#print axioms FC.Fibre.ATG.H.Six.Beta.derivative
