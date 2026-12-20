import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace SFC3.Bands

variable {K s r α : ℝ}

structure Interval (K s r : ℝ) : Prop where
  scale : 2 ≤ K
  lower : 1 ≤ s
  size : 2*r ≤ K*s^2

structure Witness (α r : ℝ) (a b : ℤ) : Prop where
  pos : 0 < b
  bound : (b:ℝ) ≤ 2*r
  err : 2*r*|(b:ℝ)*α-a| ≤ 1

/-- The first summand is strictly below half even at a closed endpoint. -/
theorem cross_bound {x y a b : ℝ} (h : Interval K s r)
    (hs : s ≤ y) (hr : y ≤ r) (hb : 0 < b) (hb' : b ≤ 2*r)
    (hw : 2*r*|b*α-a| ≤ 1) (hx : 2*K*y^3*|x/y-α| < 1) :
    |b*x-a*y| < 1 := by
  have hy := lt_of_lt_of_le zero_lt_one (h.lower.trans hs)
  have ht : b ≤ K*y^2 := hb'.trans (h.size.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h.lower) hs 2)
      (by linarith only [h.scale])))
  have he : |x-y*α| = y*|x/y-α| := by
    rw [show x-y*α = y*(x/y-α) by field_simp,abs_mul,abs_of_pos hy]
  have h1 : 2*b*|x-y*α| < 1 := by
    rw [he]
    linarith only [hx,mul_le_mul_of_nonneg_right ht (mul_nonneg hy.le (abs_nonneg (x/y-α)))]
  have h2 : 2*y*|b*α-a| ≤ 1 := by
    linarith only [hw,mul_le_mul_of_nonneg_right hr (abs_nonneg (b*α-a))]
  rw [show b*x-a*y = b*(x-y*α)+y*(b*α-a) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_pos hb,abs_of_pos hy]
  linarith only [h1,h2]

variable {x y a b : ℤ}

theorem cross_eq (h : Interval K s r) (hs : s ≤ (y:ℝ)) (hr : (y:ℝ) ≤ r)
    (hw : Witness α r a b) (hx : 2*K*(y:ℝ)^3*|(x:ℝ)/y-α| < 1) :
    b*x = a*y := by
  have ht := cross_bound h hs hr (by exact_mod_cast hw.pos : (0:ℝ) < b) hw.bound hw.err hx
  have he : |b*x-a*y| < (1:ℤ) := by exact_mod_cast ht
  have := abs_lt.mp he
  omega

theorem primitive_eq (hy : 0 < y) (hb : 0 < b) (hc : Int.gcd x y = 1)
    (ha : Int.gcd a b = 1) (he : b*x = a*y) :
    x = a ∧ y = b := by
  have h1 : y ∣ b := (Int.isCoprime_iff_gcd_eq_one.mpr hc).symm.dvd_of_dvd_mul_right
    (by rw [he]; exact dvd_mul_left _ _)
  have h2 : b ∣ y := (Int.isCoprime_iff_gcd_eq_one.mpr ha).symm.dvd_of_dvd_mul_left
    (by rw [← he]; exact dvd_mul_right _ _)
  have e := le_antisymm (Int.le_of_dvd hb h1) (Int.le_of_dvd hy h2)
  subst b
  exact ⟨mul_right_cancel₀ hy.ne' ((mul_comm x y).trans he),rfl⟩

theorem witness_eq (h : Interval K s r) (hs : s ≤ (y:ℝ)) (hr : (y:ℝ) ≤ r)
    (hw : Witness α r a b) (hx : 2*K*(y:ℝ)^3*|(x:ℝ)/y-α| < 1)
    (hc : Int.gcd x y = 1) (ha : Int.gcd a b = 1) :
    x = a ∧ y = b := by
  have hy : (0:ℝ) < y := lt_of_lt_of_le zero_lt_one (h.lower.trans hs)
  exact primitive_eq (by exact_mod_cast hy) hw.pos hc ha (cross_eq h hs hr hw hx)

end SFC3.Bands
