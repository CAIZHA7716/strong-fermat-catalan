import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Arch

/-! A lower bound for γ + log(2π), with a finite integer certificate.
The error bound for the harmonic sum is proved using log x ≤ sinh(log x). -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
noncomputable section
namespace FC.Fees
open Real Filter

def lower (n : ℕ) : ℝ := (harmonic n:ℝ) - log n - (1/n)/2

theorem lower_succ {n : ℕ} (hn : 0<n) : lower n ≤ lower (n+1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx : 1 ≤ ((n:ℝ)+1)/n := by rw [le_div_iff₀ hn']; linarith
  have h := self_le_sinh_iff.mpr (log_nonneg hx)
  rw [sinh_log (by positivity),log_div (by positivity) hn'.ne'] at h
  have hid : (((n:ℝ)+1)/n - (((n:ℝ)+1)/n)⁻¹)/2 =
      ((n:ℝ)+1)⁻¹/2+(1/n)/2 := by field_simp;ring
  rw [hid] at h
  unfold lower
  rw [harmonic_succ]
  push_cast
  simp only [one_div] at h ⊢
  linarith only [h]

theorem lower_gamma {n : ℕ} (hn : 0<n) : lower n ≤ eulerMascheroniConstant := by
  have hlim : Tendsto lower atTop (nhds eulerMascheroniConstant) := by
    have h := tendsto_harmonic_sub_log.sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 2)
    unfold lower
    simpa only [zero_div,sub_zero] using h
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (lower_succ (by omega))

def floorSum : ℕ → ℕ
  | 0 => 0
  | n+1 => floorSum n + 10^12/(n+1)

theorem floor_bound (n : ℕ) : (floorSum n:ℝ) ≤ 10^12*(harmonic n:ℝ) := by
  induction n with
  | zero => norm_num [floorSum]
  | succ n ih =>
    have h := Nat.div_mul_le_self (10^12) (n+1)
    have h' : (((10^12/(n+1):ℕ):ℝ))*((n:ℝ)+1) ≤ 10^12 := by exact_mod_cast h
    have h'' : ((10^12/(n+1):ℕ):ℝ) ≤ 10^12*((n:ℝ)+1)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact h'
    rw [floorSum,harmonic_succ,Nat.cast_add]
    simp only [Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
    linarith only [ih,h'']

theorem gamma_lower : 0.57721534 < eulerMascheroniConstant := by
  have h := lower_gamma (n:=512) (by decide)
  have f := floor_bound 512
  rw [show floorSum 512=6816516534341 by decide +kernel] at f
  unfold lower at h
  norm_num only [Nat.cast_ofNat] at h f
  rw [show (512:ℝ)=2^9 by norm_num,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [f,h,log_two_lt_d9]

theorem basic_log {x : ℝ} (h : 0<x) : 1-1/x ≤ log x ∧ log x ≤ x-1 := by
  have hi := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hi
  refine ⟨?_,log_le_sub_one_of_pos h⟩
  rw [one_div]
  linarith

theorem log_approx {x : ℝ} (hx : 0<x) (n k : ℕ) :
    1 - 1/(x^n/2^k) ≤ n*log x - k*log 2 ∧
    n*log x - k*log 2 ≤ x^n/2^k - 1 := by
  have h := basic_log (show 0 < x^n/2^k by positivity)
  rwa [log_div (by positivity) (by positivity),log_pow,log_pow] at h

theorem log_pi_lower : 1.83787705 < log (2*π) := by
  have h := (log_approx (by norm_num : (0:ℝ)<6.2831853) 66 175).1
  have h' : 1.83787705 < log 6.2831853 := by
    norm_num at h
    linarith only [h,log_two_gt_d9]
  exact h'.trans (log_lt_log (by norm_num) (by linarith only [pi_gt_d20]))

def G : ℝ := eulerMascheroniConstant + log (2*π)

theorem G_lower : 2.41509239 < G := by
  unfold G
  linarith only [gamma_lower,log_pi_lower]

end FC.Fees
#print axioms FC.Fees.lower_gamma
#print axioms FC.Fees.G_lower
