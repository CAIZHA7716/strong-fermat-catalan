import Beta13Gamma
import Beta13Sine
import Mathlib.NumberTheory.Harmonic.GammaDeriv

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Fibre.ATG.H.Six.Beta
open Filter Set HurwitzZeta Complex
open scoped Topology Real

def scale : ℝ := Real.log (2*π)+Real.eulerMascheroniConstant+Real.log 3
def transfer (s : ℂ) :=
  4*func s (2*π)*Complex.Gamma s*Complex.sin ((π:ℂ)*s/2)*weight*func s 3

theorem functional {s : ℂ} (hs : 0<s.re) : U (1-s)=transfer s * U s := by
  have hn (n : ℕ) : s≠ -(n:ℂ) := by
    intro h
    rw [h,neg_re,natCast_re] at hs
    have h0 : (0:ℝ)≤n := Nat.cast_nonneg n
    linarith
  rw [show U (1-s)=2*hurwitzZetaOdd third (1-s) from rfl,hurwitzZetaOdd_one_sub _ hn,
    sine_all,transfer,func,func,ofReal_mul,ofReal_ofNat,ofReal_ofNat]
  ring

theorem transfer_deriv :
    HasDerivAt transfer (-(scale:ℂ)*transfer 1) 1 := by
  have h : HasDerivAt (fun s : ℂ => (π:ℂ)*s/2) ((π:ℂ)*1/2) 1 :=
    ((hasDerivAt_id' _).const_mul _).div_const _
  have hs : HasDerivAt (fun s : ℂ => Complex.sin ((π:ℂ)*s/2)) 0 1 := by
    simpa [Complex.cos_pi_div_two,Function.comp_def] using (Complex.hasDerivAt_sin _).comp 1 h
  have h₂ := (diff (1:ℂ) (by positivity : (0:ℝ)<2*π)).const_mul (4:ℂ)
  have h₃ := diff (1:ℂ) (by norm_num : (0:ℝ)<3)
  have hh := ((((h₂.fun_mul Complex.hasDerivAt_Gamma_one).fun_mul hs).mul_const weight).fun_mul h₃)
  convert hh using 1
  · rfl
  simp only [scale,ofReal_add,transfer,df,Complex.Gamma_one,mul_one,Complex.sin_pi_div_two]
  ring

theorem transfer_value : transfer 1*U 1=1/3 := by
  rw [←functional (by norm_num : 0<(1:ℂ).re),sub_self,U_zero]

theorem identity :
    deriv U 1=((scale:ℂ)+3*ratio)*U 1 := by
  have h₁ := transfer_value
  have hh : HasDerivAt (fun s : ℂ => U (1-s)) (ratio:ℂ) 1 := by
    have h := (U_diff (1-1)).hasDerivAt.comp (1:ℂ) ((hasDerivAt_id' (1:ℂ)).const_sub 1)
    simpa only [sub_self,Function.comp_def,U_deriv_zero,mul_neg,mul_one,neg_neg] using h
  have he : (fun s : ℂ => U (1-s)) =ᶠ[𝓝 (1:ℂ)] (fun s => transfer s*U s) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (Ioi_mem_nhds (show (0:ℝ)<(1:ℂ).re by norm_num))] with s hs
    exact functional hs
  have h₂ := (hh.congr_of_eventuallyEq he.symm).unique (transfer_deriv.fun_mul (U_diff 1).hasDerivAt)
  linear_combination -3*U 1*h₂-3*(deriv U 1-(scale:ℂ)*U 1)*h₁

end FC.Fibre.ATG.H.Six.Beta
#print axioms FC.Fibre.ATG.H.Six.Beta.functional
#print axioms FC.Fibre.ATG.H.Six.Beta.transfer_deriv
#print axioms FC.Fibre.ATG.H.Six.Beta.transfer_value
#print axioms FC.Fibre.ATG.H.Six.Beta.identity
