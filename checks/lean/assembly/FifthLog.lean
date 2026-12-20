import FifthEqual
import Mathlib.Analysis.Complex.ExponentialBounds

/- Last comparison and the conversion from natural logarithms to the
   power-of-two cutoff used by the integral descent. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace SFC5
open Real

def side (L R : ℤ) := max |L| |R|
def total (L R : ℤ) := max (side L R) |L+R|

/-- Costs are one-sided rational bounds. Their derivation from the six local
    cases, the archimedean integral and the admissible profile is separate. -/
noncomputable def price : ℝ := 25.434027 + 36 * (-0.35409597) +
    10.18313178 * log 2 + 4.83884926 * log 3 + 5.69420450 * log 5

def Compare (L R : ℤ) : Prop :=
  1.30826 * log (side L R) ≤ log (total L R) + price

def Spectral (k : ℤ) : Prop :=
  ∀ x y b : ℤ, x ≠ 0 → y ≠ 0 → 0 < b → IsCoprime x y →
    x^5-y^5=k*b^2 → Compare (x^5) (-y^5)

def Log114 (k : ℤ) : Prop :=
  ∀ x y b : ℤ, x ≠ 0 → y ≠ 0 → 0 < b → IsCoprime x y →
    x^5-y^5=k*b^2 → log (total (x^5) (-y^5)) < 114

theorem price_lt : price < 34.22547 := by
  unfold price
  linarith only [log_two_lt_d9,log_three_lt_d9,log_five_lt_d9]

variable {L R k : ℤ}

theorem sizes (h : L ≠ 0) :
    0 < side L R ∧ side L R ≤ total L R ∧ total L R ≤ 2 * side L R := by
  have hp : 0 < side L R := lt_of_lt_of_le (abs_pos.mpr h) (le_max_left _ _)
  refine ⟨hp,le_max_left _ _,max_le (by omega) ?_⟩
  have hh := abs_add_le L R
  unfold side
  omega

theorem height114 (h : L ≠ 0) (hc : Compare L R) : log (total L R) < 114 := by
  obtain ⟨hp,hq,ht⟩ := sizes (R:=R) h
  have hs : (0:ℝ) < side L R := by exact_mod_cast hp
  have hm : (0:ℝ) < total L R := by exact_mod_cast hp.trans_le hq
  have h2 : (total L R : ℝ) ≤ 2 * side L R := by exact_mod_cast ht
  have h3 := log_le_log hm h2
  rw [log_mul (by norm_num) hs.ne'] at h3
  unfold Compare at hc
  linarith only [hc,h3,price_lt,log_two_lt_d9]

theorem integral165 {M : ℤ} (hp : 0<M) (hm : log M < 114) : M < 2^165 := by
  have h : log (M:ℝ) < log ((2:ℝ)^165) := by
    rw [log_pow]
    norm_num
    linarith only [hm,log_two_gt_d9]
  have hq : (M:ℝ) < (2:ℝ)^165 := (log_lt_log_iff (by exact_mod_cast hp) (by positivity)).mp h
  exact_mod_cast hq

theorem Spectral.limit (h : Spectral k) : Log114 k := by
  intro x y b hx hy hb hc he
  exact height114 (pow_ne_zero _ hx) (h x y b hx hy hb hc he)

theorem Log114.bound (h : Log114 k) : Height k := by
  intro x y b hx hy hb hc he
  obtain ⟨hp,hq,_⟩ := sizes (R:=-y^5) (pow_ne_zero 5 hx)
  have hh := integral165 (hp.trans_le hq) (h x y b hx hy hb hc he)
  have hum := max_lt_iff.mp (hq.trans_lt hh)
  simpa only [abs_neg] using hum

theorem equal_of_log (h : Log114 1) : FC.Papers.DarmonMerel := equal_field h.bound

theorem equal_of_comparison (h : Spectral 1) : FC.Papers.DarmonMerel :=
  equal_of_log h.limit

end SFC5
#print SFC5.Log114
#print SFC5.Spectral
#print axioms SFC5.price_lt
#print axioms SFC5.height114
#print axioms SFC5.integral165
#print axioms SFC5.equal_of_log
#print axioms SFC5.equal_of_comparison
