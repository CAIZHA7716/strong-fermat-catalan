import Arch13Roots
import Costs

/-! A rational cutoff for the small roots. The expansion of
(1+y)(9+y)^3 lets us compare the terms one by one, with no
differentiation or numerical root isolation. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Infinity24.Sharp
open Jet Real
variable {x J : ℂ} {z : ℝ}

theorem small (h : Poles.fibre x J) (hj : 50000≤‖J‖) (hx : ‖x‖<1) :
    ‖x‖ < (0.39741:ℝ)^3 := by
  have ht : 64*‖J‖*‖x‖^3 ≤ (‖x‖+1)*(9+‖x‖)^3 := by
    have hu := congrArg norm h
    rw [norm_mul,norm_pow,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat] at hu
    rw [←hu]
    have ha := norm_sub_le x 1
    have hb := norm_sub_le (9:ℂ) x
    rw [norm_one] at ha
    rw [Complex.norm_ofNat] at hb
    exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hb 3) (by positivity) (by positivity)
  by_contra! h₀
  have h₁ := mul_le_mul_of_nonneg_right h₀ (norm_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right h₀ (sq_nonneg ‖x‖)
  have h₃ := mul_le_mul_of_nonneg_right hx.le (pow_nonneg (norm_nonneg x) 3)
  have h₄ := mul_le_mul_of_nonneg_right hj (pow_nonneg (norm_nonneg x) 3)
  linarith only [ht,h₀,h₁,h₂,h₃,h₄]

theorem small_log (h : Poles.fibre x J) (hj : 50000≤‖J‖) (hx : ‖x‖<1)
    (hz : 0≤z) (he : z^3=‖x‖) : 3*log (1+z) ≤ 1.003867 := by
  have ha : z ≤ 0.39741 := by
    by_contra! hgt
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.39741) hgt.le 3
    rw [he] at hu
    exact (small h hj hx).not_ge hu
  have hh := log_le_log (by positivity : 0<1+z) (add_le_add_right ha 1)
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(1+0.39741)/(7/5))
  rw [log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)] at hl
  linarith only [hh,hl,Fees.log7.2,Fees.log5.1]

theorem large_log (h : Poles.fibre x J) (hj : 50000≤‖J‖) (hx : 1≤‖x‖)
    (hz : 0≤z) (he : z^3=‖x‖) :
    3*log (1+z) ≤ log (64*‖J‖) + 0.020418 := by
  obtain ⟨h₁,h₂⟩ := large h hj hx
  have h₃ : 147≤z := by
    by_contra! hz'
    have ht := pow_lt_pow_left₀ hz' hz (by decide : (3:ℕ)≠0)
    rw [he] at ht
    exact h₁.not_gt ht
  have hp : 0<z := by linarith
  have hj' : 0<64*‖J‖ := by linarith
  have h₄ := log_le_sub_one_of_pos (div_pos (by positivity : 0<1+z) hp)
  have h₅ : (1+z)/z ≤ 1+1/147 := (div_le_iff₀ hp).mpr (by linarith)
  have h₆ := log_le_sub_one_of_pos (div_pos (pow_pos hp 3) hj')
  have h₇ : z^3/(64*‖J‖) ≤ 1+29/3200000 := (div_le_iff₀ hj').mpr
    (by linarith only [h₂,he,hj])
  rw [log_div (by positivity) hp.ne'] at h₄
  rw [log_div (by positivity) hj'.ne',log_pow,Nat.cast_ofNat] at h₆
  linarith only [h₄,h₅,h₆,h₇]

end FC.Fibre.Infinity24.Sharp
#print axioms FC.Fibre.Infinity24.Sharp.small_log
#print axioms FC.Fibre.Infinity24.Sharp.large_log
