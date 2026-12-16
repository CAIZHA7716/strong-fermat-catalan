import Gain
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
namespace FC.Gain

theorem checkSixRegular : 3.01569 < value (short [(1,2,true)] (17/2) (15/2) 5.758) := by
  have h := single (t:=short [(1,2,true)] (17/2) (15/2) 5.758) (a:=3.01569) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkSixTwo : 3.17001 < value (short [(1,2,true)] (19/2) (15/2) 6.335) := by
  have h := single (t:=short [(1,2,true)] (19/2) (15/2) 6.335) (a:=3.17001) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkSixThree : 2.45188 < value (short [(1,2,true)] 7 6 4.726) := by
  have h := single (t:=short [(1,2,true)] 7 6 4.726) (a:=2.45188) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkSixIncrement : 0.18213 < value (short [(1,2,true)] (1/2) (1/2) 0.341) := by
  have h := single (t:=short [(1,2,true)] (1/2) (1/2) 0.341) (a:=0.18213) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkThirteen : 2.26212 < value (short [(1,2,true)] (13/2) (11/2) 4.381) := by
  have h := single (t:=short [(1,2,true)] (13/2) (11/2) 4.381) (a:=2.26212) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkThirteenTwo : 2.36145 < value (short [(1,2,true)] (15/2) (11/2) 4.931) := by
  have h := single (t:=short [(1,2,true)] (15/2) (11/2) 4.931) (a:=2.36145) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkThirteenThree : 1.68348 < value (short [(1,2,true)] 5 4 3.342) := by
  have h := single (t:=short [(1,2,true)] 5 4 3.342) (a:=1.68348) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

end FC.Gain
#print axioms FC.Gain.checkSixRegular
#print axioms FC.Gain.checkSixTwo
#print axioms FC.Gain.checkSixThree
#print axioms FC.Gain.checkSixIncrement
#print axioms FC.Gain.checkThirteen
#print axioms FC.Gain.checkThirteenTwo
#print axioms FC.Gain.checkThirteenThree
