import Euler

/-! Spectral fees in the reciprocal variable. The first expressions are the
finite sums after integration. The last theorems certify the decimal bounds.
All these profiles have endpoint ratio at most 5. Only 2,3,4 can overlap. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace FC.Fees
open Real

abbrev Interval := ℝ × ℝ × ℝ

def mass (I : Interval) := I.2.2*(I.2.1-I.1)
def ff (x : ℝ) := x*log x

def diagonal (I : Interval) : ℝ :=
  let (a,b,k) := I
  k^2*(ff b-ff a-ff (b-a)-(b-a)*G)/2

def common (I J : Interval) : ℝ :=
  let (a,b,k) := I
  let (c,d,h) := J
  if b≤c then -k*h*(ff (d-a)-ff (c-a)-ff (d-b)+ff (c-b))/2 else 0

def reflected (I J : Interval) : ℝ :=
  let (a,b,k) := I
  let (c,d,h) := J
  k*h*(ff (b+d)-ff (b+c)-ff (a+d)+ff (a+c))/4

def finite (I J : Interval) (q : ℝ) : ℝ :=
  let (a,b,k) := I
  let (c,d,h) := J
  k*h*max 0 (min b (d/q)-max a (c/q))

def cross (I J : Interval) :=
  common I J + reflected I J +
    (finite I J 2 + finite I J 4)*log 2 + finite I J 3*log 3

def fee (L : List Interval) :=
  ((L.map diagonal).sum + (L.map fun I => (L.map (cross I)).sum).sum) /
    (2*(L.map mass).sum)

def F2 : List Interval := [(1/2,1,2)]
def F3 : List Interval := [(1/3,1,2)]
def F : List Interval := [(1/4,1,2)]
def W : List Interval := [(1/4,1/3,1),(1/3,5/6,2),(5/6,1,1)]
def D4 : List Interval := [(1/4,1/2,1),(1/2,1,2)]
def D : List Interval := [(1/5,1/2,1),(1/2,1,2)]

theorem log5 : 1.6094379 < log 5 ∧ log 5 < 1.609438 := by
  have h := log_approx (by norm_num : (0:ℝ)<5) 146 339
  rw [show (2:ℝ)^339=2^170*2^169 from pow_add _ 170 169] at h
  norm_num at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem log7 : 1.9459101 < log 7 ∧ log 7 < 1.9459102 := by
  have h := log_approx (by norm_num : (0:ℝ)<7) 109 306
  rw [show (2:ℝ)^306=2^153*2^153 from pow_add _ 153 153] at h
  norm_num at h
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

theorem log11 : log 11 < 2.3978953 := by
  have h := (log_approx (by norm_num : (0:ℝ)<11) 37 128).2
  norm_num at h
  linarith only [h,log_two_lt_d9]

theorem log13 : 2.5649488 < log 13 := by
  have h := (log_approx (by norm_num : (0:ℝ)<13) 10 37).1
  norm_num at h
  linarith only [h,log_two_gt_d9]


theorem l4 : log 4 = log 2 + log 2 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

theorem l6 : log 6 = log 2 + log 3 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

theorem l8 : log 8 = log 2 + log 4 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

theorem l9 : log 9 = log 3 + log 3 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

theorem l10 : log 10 = log 2 + log 5 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

theorem l12 : log 12 = log 3 + log 4 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

theorem l15 : log 15 = log 3 + log 5 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

theorem l18 : log 18 = log 2 + log 9 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

theorem l20 : log 20 = log 2 + log 10 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

theorem l24 : log 24 = log 3 + log 8 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

theorem l30 : log 30 = log 3 + log 10 := by
  rw [←log_mul (by norm_num) (by norm_num)];norm_num

set_option linter.unusedSimpArgs false
theorem closedF2 : fee F2 = -G/2 + 7/2*log 2 - 3/2*log 3 := by
  norm_num [fee,F2,mass,diagonal,cross,common,reflected,finite,ff,max_def,min_def]
  simp (disch := norm_num) only [log_div,log_one,l4,l6,l8,l9,l10,l12,l15,l18,l20,l24,l30]
  ring

theorem costF2 : fee F2 < -0.42944 := by
  rw [closedF2]
  linarith only [G_lower,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,
    log_three_lt_d9,log5.1,log5.2,log7.1,log7.2,log11,log13]

theorem closedF3 : fee F3 = -G/2-5/4*log 2 + 3/2*log 3 := by
  norm_num [fee,F3,mass,diagonal,cross,common,reflected,finite,ff,max_def,min_def]
  simp (disch := norm_num) only [log_div,log_one,l4,l6,l8,l9,l10,l12,l15,l18,l20,l24,l30]
  ring

theorem costF3 : fee F3 < -0.42605 := by
  rw [closedF3]
  linarith only [G_lower,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,
    log_three_lt_d9,log5.1,log5.2,log7.1,log7.2,log11,log13]

theorem closedF : fee F = -G/2+23/6*log 2-7/18*log 3-5/6*log 5 := by
  norm_num [fee,F,mass,diagonal,cross,common,reflected,finite,ff,max_def,min_def]
  simp (disch := norm_num) only [log_div,log_one,l4,l6,l8,l9,l10,l12,l15,l18,l20,l24,l30]
  ring

theorem costF : fee F < -0.31891 := by
  rw [closedF]
  linarith only [G_lower,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,
    log_three_lt_d9,log5.1,log5.2,log7.1,log7.2,log11,log13]

theorem closedW : fee W = -9/20*G + 11/20*log 2 - 37/180*log 3 + 5/12*log 5 - 7/30*log 7 + 11/30*log 11 - 13/60*log 13 := by
  norm_num [fee,W,mass,diagonal,cross,common,reflected,finite,ff,max_def,min_def]
  simp (disch := norm_num) only [log_div,log_one,l4,l6,l8,l9,l10,l12,l15,l18,l20,l24,l30]
  ring

theorem costW : fee W < -0.39133 := by
  rw [closedW]
  linarith only [G_lower,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,
    log_three_lt_d9,log5.1,log5.2,log7.1,log7.2,log11,log13]

theorem closedD4 : fee D4 = -9/20*G + 67/20*log 2 - 41/60*log 3 - log 5/2 := by
  norm_num [fee,D4,mass,diagonal,cross,common,reflected,finite,ff,max_def,min_def]
  simp (disch := norm_num) only [log_div,log_one,l4,l6,l8,l9,l10,l12,l15,l18,l20,l24,l30]
  ring

theorem costD4 : fee D4 < -0.32018 := by
  rw [closedD4]
  linarith only [G_lower,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,
    log_three_lt_d9,log5.1,log5.2,log7.1,log7.2,log11,log13]

theorem closedD : fee D = -23/52*G + 11/13*log 2 - 137/156*log 3 + 15/26*log 5 + 7/52*log 7 := by
  norm_num [fee,D,mass,diagonal,cross,common,reflected,finite,ff,max_def,min_def]
  simp (disch := norm_num) only [log_div,log_one,l4,l6,l8,l9,l10,l12,l15,l18,l20,l24,l30]
  ring

theorem costD : fee D < -0.256040 := by
  rw [closedD]
  linarith only [G_lower,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,
    log_three_lt_d9,log5.1,log5.2,log7.1,log7.2,log11,log13]

end FC.Fees
#print axioms FC.Fees.costF2
#print axioms FC.Fees.costF3
#print axioms FC.Fees.costF
#print axioms FC.Fees.costW
#print axioms FC.Fees.costD4
#print axioms FC.Fees.costD
