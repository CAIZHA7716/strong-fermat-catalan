import ThirteenProfile
import FeeBridgeComparison

/-! Evaluation of the exact spectral fee for the 13 profile. Each
logarithmic estimate uses a rational power close to a power of two. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 6800
set_option exponentiation.threshold 2048
noncomputable section
namespace FC.Thirteen
open Real Fees FeeBridge

def layers : List Fees.Interval :=
  [(1/5,15/53,1),(15/53,15/22,2),(15/22,1,1)]

theorem match_u : FeeBridge.Match u layers := by
  refine ⟨?_,?_,?_,supported.mass_pos⟩
  · norm_num [rev,toSeg,u,layers]
  · norm_num [FeeBridge.Good,layers,Proper]
  · norm_num [FeeBridge.Sorted,layers]

theorem cert11 : 2.3978952 < log 11 := by
  have h := (log_approx (by norm_num : (0:ℝ)<11) 37 128).1
  norm_num at h
  linarith only [h,log_two_gt_d9]

theorem cert17 : 2.8332124 < log 17 := by
  have h := (log_approx (by norm_num : (0:ℝ)<17) 57 233).1
  norm_num at h
  linarith only [h,log_two_gt_d9]

theorem cert19 : 2.9444384 < log 19 := by
  have h := (log_approx (by norm_num : (0:ℝ)<19) 113 480).1
  norm_num at h
  linarith only [h,log_two_gt_d9]

theorem cert31 : 3.4339865 < log 31 := by
  have h := (log_approx (by norm_num : (0:ℝ)<31) 22 109).1
  norm_num at h
  linarith only [h,log_two_gt_d9]

theorem cert37 : log 37 < 3.6109182 := by
  have h := (log_approx (by norm_num : (0:ℝ)<37) 43 224).2
  norm_num at h
  linarith only [h,log_two_lt_d9]

theorem cert53 : log 53 < 3.9702926 := by
  have h := (log_approx (by norm_num : (0:ℝ)<53) 114 653).2
  norm_num at h
  linarith only [h,log_two_lt_d9]

theorem cert97 : 4.5747109 < log 97 := by
  have h := (log_approx (by norm_num : (0:ℝ)<97) 5 33).1
  norm_num at h
  linarith only [h,log_two_gt_d9]

theorem expand4 : log 4 = log 2 + log 2 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand6 : log 6 = log 2 + log 3 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand15 : log 15 = log 3 + log 5 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand22 : log 22 = log 2 + log 11 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand30 : log 30 = log 2 + log 3 + log 5 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand38 : log 38 = log 2 + log 19 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand68 : log 68 = log 2 + log 2 + log 17 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand110 : log 110 = log 2 + log 5 + log 11 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand128 : log 128 = log 2 + log 2 + log 2 + log 2 + log 2 + log 2 + log 2 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand265 : log 265 = log 5 + log 53 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand465 : log 465 = log 3 + log 5 + log 31 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand1125 : log 1125 = log 3 + log 3 + log 5 + log 5 + log 5 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem expand1166 : log 1166 = log 2 + log 11 + log 53 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem closed_u : fee layers =
     - 11639/27956*G - 2689/13978*log 2 - 16535/83868*log 3 + 4855/13978*log 5
     + 1855/27956*log 7 - 2794/6989*log 11 - 1870/6989*log 17 - 1045/6989*log 19
     - 2325/27956*log 31 + 9805/27956*log 37 + 16801/27956*log 53 - 5141/27956*log 97 := by
  norm_num [fee,layers,Fees.mass,diagonal,cross,common,reflected,finite,ff,max_def,min_def]
  simp (disch := norm_num) only [log_div,log_one,expand4,expand6,expand15,expand22,expand30,expand38,expand68,expand110,expand128,expand265,expand465,expand1125,expand1166]
  ring

theorem cost_u : fee layers < -0.2985 := by
  rw [closed_u]
  linarith only [G_lower,log_two_gt_d9,log_three_gt_d9,log5.2,log7.2,
    cert11,cert17,cert19,cert31,cert37,cert53,cert97]

end FC.Thirteen
#print axioms FC.Thirteen.cost_u
#print axioms FC.Thirteen.match_u
