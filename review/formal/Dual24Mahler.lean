import Dual24Polynomial
import HeightInfinity24Metric
import Costs

/-! Coarse estimate with the actual leading coefficient. The sum of
the absolute coefficients is bounded by 2952 times the original height
parameter, so the budget 3172 used in the scalar argument suffices. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace FC.Thirteen.Dual
open Real Polynomial

def powers : Finset ℕ := {0,3,6,9,12,15,18,21,24}

theorem poly_support (b c : ℂ) : (poly b c).support ⊆ powers := by
  intro i hi
  by_contra hn
  simp [powers] at hn
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hn
  rw [Polynomial.mem_support_iff] at hi
  simp only [poly,coeff_add,coeff_C_mul_X_pow,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,ite_false,
    add_zero] at hi
  contradiction

theorem measure_bound {b c : ℂ} {M : ℝ} (hb : ‖b‖≤M) (hc : ‖c‖≤M) :
    (poly b c).mahlerMeasure ≤ 2952*M := by
  have h₁ : ‖32*c-4*b‖ ≤ 36*M := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    norm_num
    linarith
  have h₂ : ‖-240*c-4*b‖ ≤ 244*M := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,norm_neg]
    norm_num
    linarith
  have h₃ : ‖696*c+4*b‖ ≤ 700*M := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    norm_num
    linarith
  have h₄ : ‖-980*c+10*b‖ ≤ 990*M := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_neg]
    norm_num
    linarith
  apply (mahlerMeasure_le_sum_norm_coeff _).trans
  rw [sum_eq_of_subset _ (by simp) (poly_support b c)]
  simp only [poly,coeff_add,coeff_C_mul_X_pow]
  norm_num [powers]
  rw [neg_mul] at h₂ h₄
  linarith only [hb,h₁,h₂,h₃,h₄]

theorem log3172 : log 3172/24 < (0.337:ℝ) := by
  have h := log_le_log (by norm_num : (0:ℝ)<3172) (by norm_num : (3172:ℝ)≤2^7*5^2)
  rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,Fees.log5.2,log_two_lt_d9]

theorem measure_log {b c : ℂ} {M : ℝ} (hb : ‖b‖≤M) (hc : ‖c‖≤M) (hn : b≠0) :
    (poly b c).logMahlerMeasure ≤ log M+24*0.337 := by
  have hm := (norm_pos_iff.mpr hn).trans_le hb
  have hp := mahlerMeasure_pos_of_ne_zero (poly_ne hn c)
  have h := log_le_log hp ((measure_bound hb hc).trans
    (show 2952*M ≤ 3172*M by linarith only [hm]))
  rw [log_mul (by norm_num) hm.ne'] at h
  rw [logMahlerMeasure_eq_log_MahlerMeasure]
  linarith only [h,log3172]

variable {I : Type} [Fintype I] {U : I → ℂ} {b c : ℂ}

theorem norm_sum (hb : b≠0) (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber b c (U i)) :
    (∑ i,log (max 1 ‖U i‖))=(poly b c).logMahlerMeasure-log ‖b‖ := by
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,poly_lead hb,norm_neg,
    poly_roots hb hcard hU hf,Multiset.map_map,add_sub_cancel_left]
  simp only [Function.comp_def,posLog_eq_log_max_one (norm_nonneg _)]
  rfl

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.measure_log
#print axioms FC.Thirteen.Dual.norm_sum
