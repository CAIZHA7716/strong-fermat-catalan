import Ledger
/-! Elementary archimedean estimates used by the two-square-root cover.
The logarithm bounds are consequences of small integer power comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FC
open Real

def Surface (τ z : ℝ) : Prop := 0 < τ ∧ 1 < z ∧
    ∃ v : ℝ, 0 < v ∧ v^3=τ ∧ z^3 = 3*v*z+2

theorem surface_cap {τ z a b : ℝ} (s : Surface τ z)
    (hb : 0 < b) (ha : 0 < a) (hab : b < a^2)
    (ht : τ ≤ b^3) (hm : 3*b*a+2 ≤ a^3) : z ≤ a := by
  obtain ⟨_,hz,v,_,hv,he⟩ := s
  have hvb : v ≤ b := by
    by_contra! hlt
    have hv3 := pow_lt_pow_left₀ hlt hb.le (by decide : 3 ≠ 0)
    linarith
  by_contra! hza
  have h1 := mul_nonneg (sub_nonneg.mpr hvb) (by linarith : 0 ≤ z)
  have h2 := mul_pos (sub_pos.mpr hza) (sub_pos.mpr hab)
  have h3 := mul_nonneg (sq_nonneg (z-a)) (by linarith : 0 ≤ z+2*a)
  linarith only [he,hm,show 0 ≤ (b-v)*z by exact h1,
    show 0 < (z-a)*(a^2-b) by exact h2,show 0 ≤ (z-a)^2*(z+2*a) by exact h3]

theorem surface_all {τ z : ℝ} (h : Surface τ z) (ht : τ ≤ 1) :
    log z / 2 ≤ log 2 / 2 := by
  have hz := surface_cap h (a:=2) (b:=1) (by norm_num) (by norm_num)
    (by norm_num) (by simpa using ht) (by norm_num)
  have hz0 : 0 < z := by linarith [h.2.1]
  linarith only [log_le_log hz0 hz]

theorem log_frac_lt {a b n k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a^n < 2^k*b^n) :
    (n:ℝ) * log ((a:ℝ)/b) < (k:ℝ) * log 2 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hp : (a:ℝ)^n < (2:ℝ)^k*(b:ℝ)^n := by exact_mod_cast h
  have ht := log_lt_log (by positivity) hp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at ht
  rw [log_div ha'.ne' hb'.ne']
  linarith only [ht]

theorem log_frac_gt {a b n k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 2^k*b^n < a^n) :
    (k:ℝ) * log 2 < (n:ℝ) * log ((a:ℝ)/b) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hp : (2:ℝ)^k*(b:ℝ)^n < (a:ℝ)^n := by exact_mod_cast h
  have ht := log_lt_log (by positivity) hp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at ht
  rw [log_div ha'.ne' hb'.ne']
  linarith only [ht]

theorem surface_half {τ z : ℝ} (s : Surface τ z) (ht : τ ≤ 1/2) :
    log z / 2 < 0.3108 := by
  have hz := surface_cap s (a:=186/100) (b:=0.794) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by norm_num)
  have h := log_frac_lt (a:=186) (b:=100) (n:=29) (k:=26)
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h
  have hz0 : 0 < z := by linarith [s.2.1]
  linarith only [h,log_le_log hz0 hz, log_two_lt_d9]

theorem surface_small {τ z : ℝ} (s : Surface τ z) (ht : τ ≤ 21/100) :
    log z / 2 < 0.2709 := by
  have hz := surface_cap s (a:=1717/1000) (b:=0.5944) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by norm_num)
  have h := log_frac_lt (a:=1717) (b:=1000) (n:=32) (k:=25)
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h
  have hz0 : 0 < z := by linarith [s.2.1]
  linarith only [h,log_le_log hz0 hz,log_two_lt_d9]

theorem log21_bounds : -1.5621 < log (21/100) ∧ log (21/100) < -1.5595 := by
  have h1 := log_frac_lt (a:=100) (b:=21) (n:=71) (k:=160)
    (by decide) (by decide) (by decide +kernel)
  have h2 := log_frac_gt (a:=100) (b:=21) (n:=4) (k:=9)
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h1 h2
  have h3 : log (21/100) = -log (100/21) := by
    rw [← log_inv,inv_div]
  constructor <;> linarith only [h1,h2,h3,log_two_lt_d9,log_two_gt_d9]

theorem log79_lower : -0.2367 < log (79/100) := by
  have h := log_frac_lt (a:=100) (b:=79) (n:=41) (k:=14)
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h
  have h' : log (79/100) = -log (100/79) := by
    rw [← log_inv,inv_div]
  linarith only [h,h',log_two_lt_d9]

end FC
#print axioms FC.surface_half
#print axioms FC.surface_small
#print axioms FC.log21_bounds
