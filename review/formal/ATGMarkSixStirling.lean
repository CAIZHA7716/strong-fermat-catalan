import ATGMarkSixHarmonic
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Only the ordinary Stirling limit at integer arguments is needed. In the scalar identity the divergent logs cancel against five harmonic sums. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Stirling Filter Topology

def stir (n : ℕ) := log (stirlingSeq n) - log π/2

theorem stir_limit : Tendsto stir atTop (𝓝 0) := by
  have h := (tendsto_stirlingSeq_sqrt_pi.log (sqrt_pos.mpr pi_pos).ne').sub_const (log π/2)
  rw [log_sqrt pi_pos.le,sub_self] at h
  exact h

theorem lf_stir {n : ℕ} (hn : 0<n) :
    lf n= (log (2*π)+log n)/2+n*log n-n+stir n := by
  rw [stir,log_stirlingSeq_formula,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_exp,lf]
  ring

theorem b_stir {L : ℕ} (hL : 0<L) :
    2*bLog (6*L)-5*H₀ (6*L)=
      5*(log (2*π)-η (6*L))-6*ell+12*stir L-2*stir (6*L) := by
  rw [b_block,lf_stir hL,lf_stir (show 0<6*L by omega),η,log_six hL]
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem b_limit : Tendsto (fun L : ℕ => 2*bLog (6*L)-5*H₀ (6*L))
    atTop (𝓝 (5*(log (2*π)-eulerMascheroniConstant)-6*ell)) := by
  have hd := dilate (by decide : 0<6)
  have h := (((((η_limit.comp hd).const_sub (log (2*π))).const_mul 5).sub_const (6*ell)).add
    (stir_limit.const_mul 12)).sub ((stir_limit.comp hd).const_mul 2)
  simp only [mul_zero,add_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (b_stir hL).symm

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.stir_limit
#print axioms FC.Fibre.ATG.H.Six.b_limit
