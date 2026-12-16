import PositiveGainTripleBands

/-! Integrate the three actual frequency bands against du/u².
The flag charge is made once, before dividing by the mass 13/10. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Positive.Dyadic
open Gain Real Set MeasureTheory
variable {f : ℝ → ℝ} {a b r z : ℝ}

theorem subint (hf : IntervalIntegrable (fun u => f u/u^2) volume 1 2)
    (ha : 1≤a) (hab : a≤b) (hb : b≤2) :
    IntervalIntegrable (fun u => f u/u^2) volume a b := by
  apply hf.mono_set
  rw [uIcc_of_le hab,uIcc_of_le (by norm_num : (1:ℝ)≤2)]
  exact Icc_subset_Icc ha hb

theorem affine (hf : IntervalIntegrable (fun u => f u/u^2) volume a b)
    (ha : 0<a) (hab : a≤b) (h : ∀ u, a<u → u<b → r*u+z ≤ f u) :
    r*(log b-log a)+z*(1/a-1/b) ≤ ∫ u in a..b, f u/u^2 := by
  rw [← int_affine ha hab]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hab
    (weighted_int (f:=fun u => r*u+z) ha hab (by fun_prop)) hf
  intro u hu
  exact div_le_div_of_nonneg_right (h u hu.1 hu.2) (sq_nonneg _)

theorem bands (hf : IntervalIntegrable (fun u => f u/u^2) volume 1 2)
    (h₁ : ∀ u, 1<u → u<5/4 → 15/8 ≤ f u)
    (h₂ : ∀ u, 5/4<u → u<2 → min (1+(3/4*u)/2) (9/4-(3/4*u)/2) ≤ f u) :
    4/5+(3/8)*log (10/9) ≤ ∫ u in (1:ℝ)..2, f u/u^2 := by
  have hi := subint hf (a:=1) (b:=5/4) le_rfl (by norm_num) (by norm_num)
  have hj := subint hf (a:=5/4) (b:=5/3) (by norm_num) (by norm_num) (by norm_num)
  have hk := subint hf (a:=5/3) (b:=2) (by norm_num) (by norm_num) le_rfl
  have h₃ := affine hi (r:=0) (z:=15/8) (by norm_num) (by norm_num) (fun u ha hb => by
    simpa only [zero_mul,zero_add] using h₁ u ha hb)
  have h₄ := affine hj (r:=3/8) (z:=1) (by norm_num) (by norm_num) (fun u ha hb => by
    apply le_trans _ (h₂ u ha (by linarith only [hb]))
    apply le_min <;> linarith only [hb])
  have h₅ := affine hk (r:= -3/8) (z:=9/4) (by norm_num) (by norm_num) (fun u ha hb => by
    apply le_trans _ (h₂ u (by linarith only [ha]) hb)
    apply le_min <;> linarith only [ha])
  have he : log (10/9)=log (5/3)-log (5/4)-(log 2-log (5/3)) := by
    rw [← log_div (by norm_num : (5:ℝ)/3≠0) (by norm_num : (5:ℝ)/4≠0),
      ← log_div (by norm_num : (2:ℝ)≠0) (by norm_num : (5:ℝ)/3≠0),
      ← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.trans hj) hk,
    ← intervalIntegral.integral_add_adjacent_intervals hi hj]
  linarith only [h₃,h₄,h₅,he]

theorem numeric {S g m : ℝ} (hf : S≤Fibre.Test.cost .short)
    (hm : 4/5+(3/8)*log (10/9) ≤ m)
    (hg : (m-S*(3/4))/(mass d5:ℝ) ≤ g) :
    0.60428 ≤ g := by
  have he : log (10/9) = log 2+log 5-2*log 3 := by
    rw [show (10:ℝ)/9=2*5/3^2 by norm_num,
      log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  rw [Zero.mass_d5] at hg
  rw [Fibre.Test.cost] at hf
  linarith only [hf,hm,hg,he,log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9,Fees.log5.1]

end FC.Positive.Dyadic
#print axioms FC.Positive.Dyadic.bands
#print axioms FC.Positive.Dyadic.numeric
