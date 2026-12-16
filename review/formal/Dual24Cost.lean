import Dual24Profile

/-! Reciprocal-axis evaluation, including all scalar contacts.
After simplification, only the primes 2, 3, 5, 17 and 29 remain. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 6800
set_option exponentiation.threshold 2048
noncomputable section
namespace FC.Thirteen.Dual
open Real Fees

theorem cert29 : 3.3672957 < log 29 := by
  have h := (log_approx (by norm_num : (0:ℝ)<29) 169 821).1
  norm_num at h
  linarith only [h,log_two_gt_d9]

private theorem e4 : log 4 = log 2 + log 2 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem e6 : log 6 = log 2 + log 3 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem e8 : log 8 = log 2 + log 2 + log 2 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem e10 : log 10 = log 2 + log 5 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem e14 : log 14 = log 2 + log 7 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem e15 : log 15 = log 3 + log 5 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem e20 : log 20 = log 2 + log 2 + log 5 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem e21 : log 21 = log 3 + log 7 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem e27 : log 27 = log 3 + log 3 + log 3 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem e44 : log 44 = log 2 + log 2 + log 11 := by
  rw [← log_mul (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
  norm_num

private theorem e51 : log 51 = log 3 + log 17 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem closed : fee bands = -35/76*G+153/76*log 2+3/76*log 3+25/114*log 5
    -17/76*log 17-29/228*log 29 := by
  norm_num [fee,bands,Fees.mass,diagonal,cross,common,reflected,finite,ff,max_def,min_def]
  simp (disch := norm_num) only [log_div,log_one,e4,e6,e8,e10,e14,e15,e20,e21,e27,e44,e51]
  ring

theorem cost : fee bands < -0.382526 := by
  rw [closed]
  linarith only [G_lower,log_two_lt_d9,log_three_lt_d9,log5.2,cert17,cert29]

theorem subtotal : log 2/2+log 3/4+fee bands+0.3741*log 2+0.1696*log 3 < 0.685 := by
  linarith only [cost,log_two_lt_d9,log_three_lt_d9]

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.closed
#print axioms FC.Thirteen.Dual.subtotal
