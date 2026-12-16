import Beta13Zeta

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Fibre.ATG.H.Six.Beta
open Filter Set HurwitzZeta Complex
open scoped Topology Real

def weight : ℂ := Real.sin (2*π*third)
def trigTerm (s : ℂ) (n : ℕ) := (Real.sin (2*π*third*n):ℂ)/(n:ℂ)^s

theorem trig_block (s : ℂ) (n : ℕ) :
    trigTerm s (3*n)+trigTerm s (3*n+1)+trigTerm s (3*n+2)=
      weight*func s 3*pair n s := by
  have ht : (0:ℝ)≤n+1/3 := by positivity
  have hu : (0:ℝ)≤n+2/3 := by positivity
  have h (a : ℝ) (ha : 0≤a) : ((3:ℂ)*(a:ℂ))^(-s)=func s 3 * func s a := by
    simpa only [func,ofReal_ofNat] using
      (Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ)≤3) ha (-s))
  have h₀ : Real.sin (2*π*third*(3*n:ℕ))=0 := by
    rw [show 2*π*third*(3*n:ℕ)=0+n*(2*π) by unfold third;push_cast;ring,
      Real.sin_add_nat_mul_two_pi,Real.sin_zero]
  have h₁ : Real.sin (2*π*third*(3*n+1:ℕ))=Real.sin (2*π*third) := by
    rw [show 2*π*third*(3*n+1:ℕ)=2*π*third+n*(2*π) by unfold third;push_cast;ring,
      Real.sin_add_nat_mul_two_pi]
  have h₂ : Real.sin (2*π*third*(3*n+2:ℕ))= -Real.sin (2*π*third) := by
    rw [show 2*π*third*(3*n+2:ℕ)=2*π-2*π*third+n*(2*π) by unfold third;push_cast;ring,
      Real.sin_add_nat_mul_two_pi,Real.sin_two_pi_sub]
  rw [trigTerm,trigTerm,trigTerm,h₀,h₁,h₂,ofReal_zero,zero_div,zero_add,ofReal_neg,
    div_eq_mul_inv,div_eq_mul_inv,←cpow_neg,←cpow_neg,
    show ((3*n+1:ℕ):ℂ)=3*((n+1/3:ℝ):ℂ) by push_cast;ring,
    show ((3*n+2:ℕ):ℂ)=3*((n+2/3:ℝ):ℂ) by push_cast;ring,h _ ht,h _ hu,weight,pair]
  ring

theorem trig_sum (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (3*N), trigTerm s n =
      weight*func s 3*∑ n ∈ Finset.range N, pair n s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3*(N+1)=3*N+1+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,Finset.sum_range_succ,mul_add,←trig_block]
    ring

theorem sine_right {s : ℂ} (hs : 1<s.re) :
    sinZeta third s=weight*func s 3*U s := by
  have h : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n≤3*n by omega) tendsto_id
  apply tendsto_nhds_unique ((hasSum_nat_sinZeta third hs).tendsto_sum_nat.comp h)
  exact ((paired hs).tendsto_sum_nat.const_mul (weight*func s 3)).congr'
    (Eventually.of_forall fun n => (trig_sum s n).symm)

theorem sine_all (s : ℂ) : sinZeta third s=weight*func s 3*U s := by
  have h₁ := (differentiableAt_sinZeta third).differentiableOn.analyticOnNhd isOpen_univ
  have ht : Differentiable ℂ (fun z => func z 3) :=
    fun z => (diff z (by norm_num : (0:ℝ)<3)).differentiableAt
  have h₂ : AnalyticOnNhd ℂ (fun z => weight*func z 3*U z) univ :=
    (((differentiable_const weight).mul ht).mul U_diff).differentiableOn.analyticOnNhd isOpen_univ
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_univ
    (mem_univ (2:ℂ)) ?_ (mem_univ s)
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (Ioi_mem_nhds (show (1:ℝ)<(2:ℂ).re by norm_num))] with z hz
  exact sine_right hz

end FC.Fibre.ATG.H.Six.Beta
#print axioms FC.Fibre.ATG.H.Six.Beta.trig_block
#print axioms FC.Fibre.ATG.H.Six.Beta.trig_sum
#print axioms FC.Fibre.ATG.H.Six.Beta.sine_right
#print axioms FC.Fibre.ATG.H.Six.Beta.sine_all
