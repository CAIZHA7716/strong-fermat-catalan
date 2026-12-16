import Campana237Rates

/-! Arithmetic input for the (2,4,5) direction and for the common
exceptional-prime terms. The angle inequalities are not postulated as axioms. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6800
noncomputable section
namespace FC.Thirteen.Dual.Five
open Gain Real

theorem oneS : 1.543 < value (short spectrum 5 4 2.534) := Sixty.cS

theorem oneL : 0.625 < value (long spectrum 5 4 1.758) := by
  have h := single (t:=long spectrum 5 4 1.758) (a:=0.625) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem twoS : 0.650 < value (short spectrum (5/2) (3/2) 1.104) := by
  have h := single (t:=short spectrum (5/2) (3/2) 1.104) (a:=0.650) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem twoL : 0.271 < value (long spectrum (5/2) (3/2) 0.761) := by
  have h := single (t:=long spectrum (5/2) (3/2) 0.761) (a:=0.271) (by decide +kernel)
  norm_num only [OfScientific.ofScientific,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_mul,Rat.cast_inv] at h ⊢
  exact h

theorem rateC : 1.05 < (3*value (short spectrum 5 4 2.534)+
    value (long spectrum 5 4 1.758))/5 := by linarith only [oneS,oneL]

theorem rateD : 0.780 < 6*value (short spectrum (5/2) (3/2) 1.104)/5 ∧
    0.325 < 6*value (long spectrum (5/2) (3/2) 0.761)/5 := by
  constructor <;> linarith only [twoS,twoL]

theorem wildB : (360:ℝ)*(8/19)*11+6*1.183*24+8*1.183 < 1848 ∧
    (360:ℝ)*(8/19)*7+6*1.183*10 < 1133 ∧
    (360:ℝ)*(8/19)*5+6*1.183*6 < 801 := by norm_num

theorem wildC : (24:ℝ)*(8/19)*5+24*1.05 < 76 ∧
    (24:ℝ)*(8/19)*3+24*1.05 < 56 ∧
    (24:ℝ)*(8/19)*2+24*1.05 < 46 := by norm_num

theorem wildD : (6:ℝ)*(8/19)*4+12*1.106 < 24 ∧
    (6:ℝ)*(8/19)*3+12*1.106 < 21 ∧
    (6:ℝ)*(8/19)*2+12*1.106 < 19 := by norm_num

theorem exceptional :
    (480:ℝ)*(8/19)*5+2*1.183*3 < 1018 ∧
    (48:ℝ)*(8/19)*3+6*1.05 < 67 ∧
    (6:ℝ)*(8/19)*2+6*1.24 < 13 := by norm_num

end FC.Thirteen.Dual.Five
#print axioms FC.Thirteen.Dual.Five.rateC
#print axioms FC.Thirteen.Dual.Five.rateD
#print axioms FC.Thirteen.Dual.Five.exceptional
