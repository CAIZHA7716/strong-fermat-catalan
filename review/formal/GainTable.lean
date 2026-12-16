import Gain
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
namespace FC.Gain

theorem checkF3 : 0.16131 < avg (short f (3/2) (1/2) 0.465) (long f (3/2) (1/2) 0.269) := by
  have h := avg_gt (s:=short f (3/2) (1/2) 0.465) (t:=long f (3/2) (1/2) 0.269) (a:=0.16131) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF4 : 0.31938 < avg (short f 2 1 0.835) (long f 2 1 0.537) := by
  have h := avg_gt (s:=short f 2 1 0.835) (t:=long f 2 1 0.537) (a:=0.31938) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF5 : 0.46375 < avg (short f (5/2) (3/2) 1.105) (long f (5/2) (3/2) 0.806) := by
  have h := avg_gt (s:=short f (5/2) (3/2) 1.105) (t:=long f (5/2) (3/2) 0.806) (a:=0.46375) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF6 : 0.60058 < avg (short f 3 2 1.364) (long f 3 2 1.037) := by
  have h := avg_gt (s:=short f 3 2 1.364) (t:=long f 3 2 1.037) (a:=0.60058) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF7 : 0.73139 < avg (short f (7/2) (5/2) 1.618) (long f (7/2) (5/2) 1.229) := by
  have h := avg_gt (s:=short f (7/2) (5/2) 1.618) (t:=long f (7/2) (5/2) 1.229) (a:=0.73139) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF9 : 0.98284 < avg (short f (9/2) (7/2) 2.116) (long f (9/2) (7/2) 1.608) := by
  have h := avg_gt (s:=short f (9/2) (7/2) 2.116) (t:=long f (9/2) (7/2) 1.608) (a:=0.98284) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkFinc : 0.11626 < avg (short f (1/2) (1/2) 0.241) (long f (1/2) (1/2) 0.183) := by
  have h := avg_gt (s:=short f (1/2) (1/2) 0.241) (t:=long f (1/2) (1/2) 0.183) (a:=0.11626) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkFinc24 : 0.23255 < avg (short f 1 1 0.482) (long f 1 1 0.366) := by
  have h := avg_gt (s:=short f 1 1 0.482) (t:=long f 1 1 0.366) (a:=0.23255) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF3_5 : 0.34576 < at3 (short f 1 0 0) (long f 2 1 0.537) := by
  have h := at3_gt (s:=short f 1 0 0) (t:=long f 2 1 0.537) (a:=0.34576) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF3_6 : 0.50707 < at3 (short f (3/2) (1/2) 0.465) (long f (5/2) (3/2) 0.806) := by
  have h := at3_gt (s:=short f (3/2) (1/2) 0.465) (t:=long f (5/2) (3/2) 0.806) (a:=0.50707) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF3_7 : 0.66469 < at3 (short f 2 1 0.835) (long f 3 2 1.037) := by
  have h := at3_gt (s:=short f 2 1 0.835) (t:=long f 3 2 1.037) (a:=0.66469) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF3_9 : 0.93913 < at3 (short f 3 2 1.364) (long f 4 3 1.419) := by
  have h := at3_gt (s:=short f 3 2 1.364) (t:=long f 4 3 1.419) (a:=0.93913) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF2_7 : 0.48391 < avg (short f (7/2) (3/2) 1.385) (long f (7/2) (3/2) 0.806) := by
  have h := avg_gt (s:=short f (7/2) (3/2) 1.385) (t:=long f (7/2) (3/2) 0.806) (a:=0.48391) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkF2_9 : 0.78565 < avg (short f (9/2) (5/2) 1.944) (long f (9/2) (5/2) 1.343) := by
  have h := avg_gt (s:=short f (9/2) (5/2) 1.944) (t:=long f (9/2) (5/2) 1.343) (a:=0.78565) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkW7 : 0.71923 < avg (short w (7/2) (5/2) 1.661) (long w (7/2) (5/2) 1.113) := by
  have h := avg_gt (s:=short w (7/2) (5/2) 1.661) (t:=long w (7/2) (5/2) 1.113) (a:=0.71923) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkW3_7 : 0.64830 < at3 (short w 2 1 0.736) (long w 3 2 0.922) := by
  have h := at3_gt (s:=short w 2 1 0.736) (t:=long w 3 2 0.922) (a:=0.64830) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkW2_7 : 0.49754 < avg (short w (7/2) (3/2) 1.135) (long w (7/2) (3/2) 0.850) := by
  have h := avg_gt (s:=short w (7/2) (3/2) 1.135) (t:=long w (7/2) (3/2) 0.850) (a:=0.49754) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkW2_9 : 0.77870 < avg (short w (9/2) (5/2) 1.839) (long w (9/2) (5/2) 1.262) := by
  have h := avg_gt (s:=short w (9/2) (5/2) 1.839) (t:=long w (9/2) (5/2) 1.262) (a:=0.77870) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkWinc : 0.23052 < avg (short w 1 1 0.495) (long w 1 1 0.376) := by
  have h := avg_gt (s:=short w 1 1 0.495) (t:=long w 1 1 0.376) (a:=0.23052) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkEight : 0.92365 < avg (axis (7/2) (5/2) 1.936) (slope (7/2) (5/2) 1.628) := by
  have h := avg_gt (s:=axis (7/2) (5/2) 1.936) (t:=slope (7/2) (5/2) 1.628) (a:=0.92365) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkEightInc : 0.14856 < avg (axis (1/2) (1/2) 0.289) (slope (1/2) (1/2) 0.243) := by
  have h := avg_gt (s:=axis (1/2) (1/2) 0.289) (t:=slope (1/2) (1/2) 0.243) (a:=0.14856) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkD4 : 0.46382 < avg (short d4 (5/2) (3/2) 1.111) (long d4 (5/2) (3/2) 0.844) := by
  have h := avg_gt (s:=short d4 (5/2) (3/2) 1.111) (t:=long d4 (5/2) (3/2) 0.844) (a:=0.46382) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkD4inc : 0.10542 < avg (short d4 (1/2) (1/2) 0.287) (long d4 (1/2) (1/2) 0.190) := by
  have h := avg_gt (s:=short d4 (1/2) (1/2) 0.287) (t:=long d4 (1/2) (1/2) 0.190) (a:=0.10542) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkD4at3 : 0.37470 < at3 (short d4 1 0 0.329) (long d4 2 1 0.616) := by
  have h := at3_gt (s:=short d4 1 0 0.329) (t:=long d4 2 1 0.616) (a:=0.37470) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkGaussianS : 0.13092 < value (short d5 (1/2) (3/10) 0.21) := by
  have h := single (t:=short d5 (1/2) (3/10) 0.21) (a:=0.13092) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

theorem checkGaussianL : 0.05329 < value (long d5 (1/2) (3/10) 0.16) := by
  have h := single (t:=long d5 (1/2) (3/10) 0.16) (a:=0.05329) (by decide +kernel)
  norm_num only [OfScientific.ofScientific, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_inv] at h ⊢
  exact h

end FC.Gain
#print axioms FC.Gain.checkF3
#print axioms FC.Gain.checkF4
#print axioms FC.Gain.checkF5
#print axioms FC.Gain.checkF6
#print axioms FC.Gain.checkF7
#print axioms FC.Gain.checkF9
#print axioms FC.Gain.checkFinc
#print axioms FC.Gain.checkFinc24
#print axioms FC.Gain.checkF3_5
#print axioms FC.Gain.checkF3_6
#print axioms FC.Gain.checkF3_7
#print axioms FC.Gain.checkF3_9
#print axioms FC.Gain.checkF2_7
#print axioms FC.Gain.checkF2_9
#print axioms FC.Gain.checkW7
#print axioms FC.Gain.checkW3_7
#print axioms FC.Gain.checkW2_7
#print axioms FC.Gain.checkW2_9
#print axioms FC.Gain.checkWinc
#print axioms FC.Gain.checkEight
#print axioms FC.Gain.checkEightInc
#print axioms FC.Gain.checkD4
#print axioms FC.Gain.checkD4inc
#print axioms FC.Gain.checkD4at3
#print axioms FC.Gain.checkGaussianS
#print axioms FC.Gain.checkGaussianL
