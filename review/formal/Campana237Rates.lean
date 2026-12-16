import SixtyRates

/-! Exact arithmetic for the (2,3,7)-full problem. The global and
local height bounds are separate mathematical inputs to the ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 6800
noncomputable section
namespace FC.Thirteen.Dual.Seven
open Gain Real

theorem oneS : 2.216 < value (short spectrum 7 6 3.583) := by
  have h := single (t:=short spectrum 7 6 3.583) (a:=2.216) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem oneL : 0.897 < value (long spectrum 7 6 2.549) := by
  have h := single (t:=long spectrum 7 6 2.549) (a:=0.897) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem twoS : 1.020 < value (short spectrum (7/2) (5/2) 1.735) := by
  have h := single (t:=short spectrum (7/2) (5/2) 1.735) (a:=1.020) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem twoL : 0.417 < value (long spectrum (7/2) (5/2) 1.163) := by
  have h := single (t:=long spectrum (7/2) (5/2) 1.163) (a:=0.417) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem rateB : 1.183 < value (short spectrum 3 2 1.463)+value (long spectrum 3 2 0.963) := by
  linarith only [Sixty.bS,Sixty.bL]

theorem rateC : 1.027 < (4*value (short spectrum (7/2) (5/2) 1.735)+
    value (short spectrum 7 6 3.583)+value (long spectrum 7 6 2.549))/7 := by
  linarith only [twoS,oneS,oneL]

theorem rateD :
    0.874 < 6*value (short spectrum (7/2) (5/2) 1.735)/7 ∧
    0.357 < 6*value (long spectrum (7/2) (5/2) 1.163)/7 := by
  constructor <;> linarith only [twoS,twoL]

theorem wildB : (480:ℝ)*(8/19)*11+8*1.183*24 < 2451 ∧
    (480:ℝ)*(8/19)*7+8*1.183*10+18*1.183 < 1531 ∧
    (480:ℝ)*(8/19)*4+8*1.183*5 < 856 := by norm_num

theorem wildC : (48:ℝ)*(8/19)*6+20*1.027 < 142 ∧
    (48:ℝ)*(8/19)*4+20*1.027 < 102 ∧
    (48:ℝ)*(8/19)*2+20*1.027 < 61 := by norm_num

theorem wildD : (6:ℝ)*(8/19)*4+12*1.24 < 25 ∧
    (6:ℝ)*(8/19)*3+12*1.24 < 23 ∧
    (6:ℝ)*(8/19)*2+12*1.24 < 20 := by norm_num

theorem seven : log 7≤3*log 2 := by
  have h := log_le_log (by norm_num : (0:ℝ)<7) (by norm_num : (7:ℝ)≤2^3)
  rw [log_pow] at h
  push_cast at h
  exact h

def overhead (d : ℝ) := d*(log 3/4+log 2/2+Fees.fee bands)

theorem sideB {h : ℝ}
    (ineq : 2*1.183*h-2451*log 2-1531*log 3-856*log 7 ≤
      2*(h+15*log 2)+8*(14*log 2+40*log 2)+overhead 480) :
    h < 23999*log 2 := by
  unfold overhead at ineq
  linarith only [ineq,cost,seven,log_two_gt_d9,log_three_lt_d9]

theorem sideC {h : ℝ}
    (ineq : 1.027*h-142*log 2-102*log 3-61*log 7 ≤
      h+42*log 2+overhead 48) :
    h < 23999*log 2 := by
  unfold overhead at ineq
  linarith only [ineq,cost,seven,log_two_gt_d9,log_three_lt_d9]

theorem sideD {h t : ℝ}
    (ineq : 1.231*t-log 2-25*log 2-23*log 3-20*log 7 ≤
      t+3*log 2+overhead 6) (ht : h≤24*t+42*log 2) :
    h < 23999*log 2 := by
  unfold overhead at ineq
  linarith only [ht,ineq,cost,seven,log_two_gt_d9,log_three_lt_d9]

end FC.Thirteen.Dual.Seven
#print axioms FC.Thirteen.Dual.Seven.rateB
#print axioms FC.Thirteen.Dual.Seven.rateC
#print axioms FC.Thirteen.Dual.Seven.rateD
#print axioms FC.Thirteen.Dual.Seven.sideB
#print axioms FC.Thirteen.Dual.Seven.sideC
#print axioms FC.Thirteen.Dual.Seven.sideD
