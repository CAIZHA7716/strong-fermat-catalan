import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace SFC3.ShortBasis
noncomputable section

def F (σ X Y : ℝ) := X^3 + σ*3*X*Y^2

def Sector (σ X R : ℝ) : Prop := σ = 1 ∨ (σ = -1 ∧ 2*|X| ≤ R)

variable {σ X Y R a : ℝ}

theorem positive_gap (hr : 0 < R) (ha : 0 ≤ a) (hu : a ≤ R) (hl : R ≤ 4*a) :
    23*R^3 ≤ 32*(a*(3*R^2-2*a^2)) := by
  have h1 := mul_le_mul_of_nonneg_right hu hr.le
  have h2 := pow_le_pow_left₀ ha hu 2
  have h3 : 0 ≤ 23*R^2-4*R*a-16*a^2 := by
    linarith only [h1,h2,sq_nonneg R]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) h3]

theorem negative_gap (hr : 0 < R) (ha : 0 ≤ a) (hu : 2*a ≤ R) (hl : R ≤ 4*a) :
    11*R^3 ≤ 16*(a*(3*R^2-4*a^2)) := by
  have h1 := mul_le_mul_of_nonneg_right hu hr.le
  have h2 := pow_le_pow_left₀ (by linarith only [ha] : 0 ≤ 2*a) hu 2
  have h3 : 0 ≤ 11*R^2-4*R*a-16*a^2 := by
    linarith only [h1,h2,sq_nonneg R]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) h3]

theorem positive_value (hn : R^2 = X^2+Y^2) :
    |F 1 X Y| = |X| *(3*R^2-2*|X|^2) := by
  have he : F 1 X Y = X*(3*R^2-2*X^2) := by unfold F; rw [hn]; ring
  rw [he,abs_mul,sq_abs,abs_of_nonneg (show 0 ≤ 3*R^2-2*X^2 by
    linarith only [hn,sq_nonneg X,sq_nonneg Y])]

theorem negative_value (hn : R^2 = X^2+Y^2) (hs : 2*|X| ≤ R) :
    |F (-1) X Y| = |X| *(3*R^2-4*|X|^2) := by
  have he : F (-1) X Y = -(X*(3*R^2-4*X^2)) := by unfold F; rw [hn]; ring
  have h := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,sq_abs] at h
  rw [he,abs_neg,abs_mul,sq_abs,abs_of_nonneg (show 0 ≤ 3*R^2-4*X^2 by
    linarith only [h,sq_nonneg R])]

theorem small_X (hr : 0 < R) (hn : R^2 = X^2+Y^2) (hs : Sector σ X R)
    (hf : 8*|F σ X Y| ≤ 5*R^3) : 4*|X| < R := by
  by_contra! big
  have hc := pow_pos hr 3
  rcases hs with rfl|⟨rfl,hu⟩
  · have hu : |X| ≤ R := by
      nlinarith only [hn,hr,sq_abs X,sq_nonneg Y,abs_nonneg X]
    rw [positive_value hn] at hf
    linarith only [positive_gap hr (abs_nonneg X) hu big,hf,hc]
  · rw [negative_value hn hu] at hf
    linarith only [negative_gap hr (abs_nonneg X) hu big,hf,hc]

theorem value_lower (hr : 0 < R) (hn : R^2 = X^2+Y^2) (hs : Sector σ X R)
    (hf : 8*|F σ X Y| ≤ 5*R^3) :
    11*|X| *R^2 ≤ 4*|F σ X Y| := by
  have h := pow_le_pow_left₀ (by positivity) (small_X hr hn hs hf).le 2
  have hu : 16*|X|^2 ≤ R^2 := by linarith only [h]
  have hv := mul_le_mul_of_nonneg_left hu (abs_nonneg X)
  rcases hs with rfl|⟨rfl,hh⟩
  · rw [positive_value hn]
    linarith only [hv,show 0 ≤ |X|^3 by positivity]
  · rw [negative_value hn hh]
    linarith only [hv]

end
end SFC3.ShortBasis
