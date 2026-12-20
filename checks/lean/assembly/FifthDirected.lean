import FifthLog

/- Use both orientations of the same 36-mark comparison, keeping their
   different costs at 2. When t is odd and st is a 3-unit, both costs
   at 3 decrease as well. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace SFC5
open Real

def weightedSide (k L R : ℤ) : ℤ := max |L| (k*|R|)

def TwoBounds (L R : ℤ) (u v : ℝ) : Prop :=
  1.30826 * log |(L:ℝ)| ≤ log (total L R) + u ∧
  1.30826 * log |(R:ℝ)| ≤ log (total L R) + v

def Directed (s t : ℤ) : Prop :=
  TwoBounds (s^5) (8*t^5) price (price-2.333*log 2) ∧
  (¬(2:ℤ) ∣ t → ¬(3:ℤ) ∣ s → ¬(3:ℤ) ∣ t →
    TwoBounds (s^5) (8*t^5) (price-0.372*log 3)
      (price-0.372*log 3-2.908*log 2))

variable {L R k s t : ℤ} {u v : ℝ}

theorem joint_log (hL : L ≠ 0) (hR : R ≠ 0) (hk : 0 < k)
    (cost : v + 1.30826 * log k ≤ u) (h : TwoBounds L R u v) :
    0.30826 * log (weightedSide k L R) ≤ u+log ((k:ℝ)+1)-log k := by
  have hw : 0 < weightedSide k L R := (abs_pos.mpr hL).trans_le (le_max_left _ _)
  have hp : 0 < total L R := (sizes (R:=R) hL).1.trans_le (sizes hL).2.1
  have hr : (0:ℝ) < k := by exact_mod_cast hk
  have hh : 1.30826 * log (weightedSide k L R) ≤ log (total L R)+u := by
    unfold weightedSide
    rcases le_total |L| (k*|R|) with he|he
    · rw [max_eq_right he,Int.cast_mul,Int.cast_abs,
        log_mul hr.ne' (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hR))]
      linarith only [h.2,cost]
    · rw [max_eq_left he,Int.cast_abs]
      exact h.1
  have hb : k*total L R ≤ (k+1)*weightedSide k L R := by
    have h1 : total L R ≤ |L|+|R| := by
      exact max_le (max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))) (abs_add_le _ _)
    have h2 : |L| ≤ weightedSide k L R := le_max_left _ _
    have h3 : k*|R| ≤ weightedSide k L R := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left h1 hk.le, mul_le_mul_of_nonneg_left h2 hk.le,h3]
  have hb' : (k:ℝ)*total L R ≤ ((k:ℝ)+1)*weightedSide k L R := by exact_mod_cast hb
  have ht : (0:ℝ) < total L R := by exact_mod_cast hp
  have hw' : (0:ℝ) < weightedSide k L R := by exact_mod_cast hw
  have hlog := log_le_log (mul_pos hr ht) hb'
  rw [log_mul hr.ne' ht.ne',log_mul (by positivity) hw'.ne'] at hlog
  linarith only [hh,hlog]

theorem three_weight (hs : s ≠ 0) (ht : t ≠ 0) (h : Directed s t) :
    weightedSide 3 (s^5) (8*t^5) < 5308416000^5 := by
  have hL := pow_ne_zero 5 hs
  have hR : (8:ℤ)*t^5 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero 5 ht)
  have hw : (0:ℝ) < weightedSide 3 (s^5) (8*t^5) := by
    apply Int.cast_pos.mpr
    exact (abs_pos.mpr hL).trans_le (le_max_left _ _)
  have hlog := joint_log hL hR (show (0:ℤ)<3 by decide)
    (by norm_num;linarith only [log_two_gt_d9,log_three_lt_d9]) h.1
  norm_num at hlog
  rw [log_four_eq] at hlog
  have hh : log (weightedSide 3 (s^5) (8*t^5)) < log ((5308416000:ℝ)^5) := by
    rw [show (5308416000:ℝ) = 2^19*3^4*5^3 by norm_num,log_pow,log_mul (by positivity)
      (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    norm_num
    linarith only [hlog,price_lt,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_five_gt_d9]
  exact_mod_cast (log_lt_log_iff hw (by positivity)).mp hh

theorem four_weight (hs : s ≠ 0) (ht : t ≠ 0) (h : Directed s t)
    (h2 : ¬(2:ℤ) ∣ t) (h3 : ¬(3:ℤ) ∣ s) (h4 : ¬(3:ℤ) ∣ t) :
    weightedSide 4 (s^5) (8*t^5) < 3906250000^5 := by
  have hL := pow_ne_zero 5 hs
  have hR : (8:ℤ)*t^5 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero 5 ht)
  have hw : (0:ℝ) < weightedSide 4 (s^5) (8*t^5) := by
    apply Int.cast_pos.mpr
    exact (abs_pos.mpr hL).trans_le (le_max_left _ _)
  have hlog := joint_log hL hR (show (0:ℤ)<4 by decide)
    (by norm_num;rw [log_four_eq];linarith only [log_two_gt_d9]) (h.2 h2 h3 h4)
  norm_num at hlog
  rw [log_four_eq] at hlog
  have hh : log (weightedSide 4 (s^5) (8*t^5)) < log ((3906250000:ℝ)^5) := by
    rw [show (3906250000:ℝ) = 2^4*5^12 by norm_num,log_pow,log_mul (by positivity)
      (by positivity),log_pow,log_pow]
    norm_num
    linarith only [hlog,price_lt,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9,log_five_lt_d9]
  exact_mod_cast (log_lt_log_iff hw (by positivity)).mp hh

end SFC5
#print axioms SFC5.joint_log
#print axioms SFC5.three_weight
#print axioms SFC5.four_weight
