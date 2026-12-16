import Dual24Profile
import Dual24Cost

/-! A single supported profile with rational checks for the 60-point
cubic comparison and the 24-point denominator comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 6800
noncomputable section
namespace FC.Thirteen.Dual.Sixty
open Gain Real

theorem bS : 0.8375 < value (short spectrum 3 2 1.463) := by
  have h := single (t:=short spectrum 3 2 1.463) (a:=0.8375) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem bL : 0.3458 < value (long spectrum 3 2 0.963) := by
  have h := single (t:=long spectrum 3 2 0.963) (a:=0.3458) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem cS : 1.543 < value (short spectrum 5 4 2.534) := by
  have h := single (t:=short spectrum 5 4 2.534) (a:=1.543) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem cL : 0.130 < value (long spectrum (5/3) (2/3) 0.412) := by
  have h := single (t:=long spectrum (5/3) (2/3) 0.412) (a:=0.130) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem two_loss : (60:ℝ)*(8/19)*(1/2)+3*1.183<16.2 ∧ (9:ℝ)*1.183<16.2 := by norm_num
theorem three_loss : (60:ℝ)*(8/19)*(7/5)+3*1.183<39 := by norm_num

theorem ledger {B C : ℕ} (pos : 0<B) (hc : C≤B)
    (h : 1.183*log B-16.2*log 2-39*log 3 ≤ log B+15*log 3+30*log 2+
      log 816372701840+60*Fees.fee bands) :
    max B C<2^768 := by
  have hu : log 816372701840 ≤ 40*log 2 := by
    have := log_le_log (by norm_num : (0:ℝ)<816372701840)
      (by norm_num : (816372701840:ℝ)≤2^40)
    rw [log_pow] at this
    push_cast at this
    exact this
  have h₂ : 0.69 < log 2 := by linarith only [Real.log_two_gt_d9]
  have hh : log (B:ℝ)<log ((2:ℝ)^768) := by
    rw [log_pow]
    push_cast
    linarith only [hu,h,cost,Real.log_two_lt_d9,Real.log_three_lt_d9,h₂]
  rw [max_eq_left hc]
  exact_mod_cast (log_lt_log_iff (by exact_mod_cast pos : (0:ℝ)<B) (by positivity)).mp hh

end FC.Thirteen.Dual.Sixty
#print axioms FC.Thirteen.Dual.Sixty.bS
#print axioms FC.Thirteen.Dual.Sixty.bL
#print axioms FC.Thirteen.Dual.Sixty.cS
#print axioms FC.Thirteen.Dual.Sixty.cL
#print axioms FC.Thirteen.Dual.Sixty.ledger
