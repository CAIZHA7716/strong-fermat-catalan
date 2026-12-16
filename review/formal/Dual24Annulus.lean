import Dual24Polynomial
import HeightInfinity24Metric

/-! Uniform control in the large parameter range. The factorization
of the denominator into powers of 1−X² and 1+X allows a rational cutoff
that avoids numerical isolation of the complex roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Thirteen.Dual
open Real

private def R : ℝ := (11/13)^3

private theorem num_bound {x : ℂ} (h : ‖x‖≤R) :
    ‖num x‖ ≤ 4*R*(2+R)^3*(1+2*R)^3 := by
  have h₁ : ‖x-2‖≤2+R := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_ofNat]
    linarith only [h]
  have h₂ : ‖2*x-1‖≤1+2*R := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_ofNat,norm_one]
    linarith only [h]
  have hr : 0<R := by norm_num [R]
  simp only [num,norm_mul,norm_pow,Complex.norm_ofNat]
  gcongr

private theorem den_bound {x : ℂ} (h : ‖x‖≤R) :
    (1-R^2)^2*(1-R)^4 ≤ ‖den x‖ := by
  have h₁ : 1-R^2 ≤ ‖1-x^2‖ := by
    have he := norm_sub_norm_le (1:ℂ) (x^2)
    rw [norm_one,norm_pow] at he
    linarith only [he,pow_le_pow_left₀ (norm_nonneg _) h 2]
  have h₂ : 1-R ≤ ‖1+x‖ := by
    have he := norm_sub_norm_le (1:ℂ) (-x)
    rw [norm_one,norm_neg,sub_neg_eq_add] at he
    linarith only [he,h]
  have h₃ : 0≤1-R^2 := by norm_num [R]
  have h₄ : 0≤1-R := by norm_num [R]
  rw [show den x=(1-x^2)^2*(1+x)^4 by unfold den;ring,norm_mul,norm_pow,norm_pow]
  gcongr

theorem large_lower {b c U : ℂ} (hc : c≠0) (hj : 50000*‖c‖≤‖b‖)
    (hf : fiber b c U) : 11/13 < ‖U‖ := by
  by_contra! h
  have ht : ‖U^3‖≤R := by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) h 3
  have hu : ‖num (U^3)‖ < 50000*‖den (U^3)‖ := by
    apply (num_bound ht).trans_lt
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (den_bound ht) (by norm_num))
    norm_num [R]
  have hx := congrArg norm (show c*num (U^3)=b*den (U^3) from hf)
  rw [norm_mul,norm_mul] at hx
  have he := mul_lt_mul_of_pos_left hu (norm_pos_iff.mpr hc)
  rw [hx,←mul_assoc,mul_comm ‖c‖] at he
  exact he.not_ge (mul_le_mul_of_nonneg_right hj (norm_nonneg _))

theorem annulus {b c U : ℂ} (hb : b≠0) (hc : c≠0) (hj : 50000*‖c‖≤‖b‖)
    (hf : fiber b c U) : 11/13 < ‖U‖ ∧ ‖U‖ < 13/11 := by
  have h := large_lower hc hj (hf.inverse hb)
  rw [norm_inv,←one_div,lt_div_iff₀ (norm_pos_iff.mpr (hf.nonzero hb))] at h
  exact ⟨large_lower hc hj hf,by linarith only [h]⟩

theorem large_log {b c U : ℂ} (hb : b≠0) (hc : c≠0) (hj : 50000*‖c‖≤‖b‖)
    (hf : fiber b c U) :
    log (‖U‖^2+1) ≤ log ‖U‖+log 2+2/143 := by
  obtain ⟨h₁,h₂⟩ := annulus hb hc hj hf
  have he : ‖U‖^2+1 ≤ 2*(145/143)*‖U‖ := by
    linarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  have hl := log_le_log (by positivity) he
  rw [log_mul (by norm_num) (norm_ne_zero_iff.mpr (hf.nonzero hb)),
    log_mul (by norm_num) (by norm_num)] at hl
  linarith only [hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<145/143)]

theorem log_norm_sum {I : Type} [Fintype I] {U : I → ℂ} {b c : ℂ}
    (hb : b≠0) (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber b c (U i)) : (∑ i,log ‖U i‖)=0 := by
  rw [← Real.log_prod (fun i _ => norm_ne_zero_iff.mpr ((hf i).nonzero hb)),
    ←norm_prod,product_one hb hcard hU hf,norm_one,log_one]

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.annulus
#print axioms FC.Thirteen.Dual.large_log
