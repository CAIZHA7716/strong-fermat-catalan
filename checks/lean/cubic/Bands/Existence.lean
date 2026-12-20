import Witness
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace SFC3.Bands

/-- Non-algorithmic existence. The real upper endpoint need not be integral. -/
theorem witness_exists (α r : ℝ) (hr : 1 ≤ r) :
    ∃ a b : ℤ, Witness α r a b ∧ Int.gcd a b = 1 := by
  let n := ⌊2*r⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr (by linarith)
  have hlo : (n:ℝ) ≤ 2*r := Nat.floor_le (by linarith)
  have hup : 2*r < (n:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨q,hq,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  refine ⟨q.num,q.den,⟨by exact_mod_cast q.pos,?_,?_⟩,?_⟩
  · push_cast
    exact (Nat.cast_le.mpr hd).trans hlo
  · push_cast
    have eq : |(q.den:ℝ)*α-q.num| = |α-q| * q.den := by
      rw [← abs_of_pos hp,← abs_mul]
      rw [abs_of_pos hp,Rat.cast_def]
      congr 1
      field_simp
    rw [eq]
    have hh := (le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)*q.den)).mp hq
    linarith only [hh,mul_le_mul_of_nonneg_right hup.le (mul_nonneg (abs_nonneg (α-(q:ℝ))) hp.le)]
  · change Nat.gcd q.num.natAbs (Int.natAbs (q.den:ℤ)) = 1
    rw [Int.natAbs_natCast]
    exact q.reduced

theorem one_pair_per_root {α K s r : ℝ} (h : Interval K s r) (hsr : s ≤ r) :
    ∃ a b : ℤ, Witness α r a b ∧ Int.gcd a b = 1 ∧
      ∀ x y : ℤ, s ≤ (y:ℝ) → (y:ℝ) ≤ r → Int.gcd x y = 1 →
        2*K*(y:ℝ)^3*|(x:ℝ)/y-α| < 1 → x = a ∧ y = b := by
  obtain ⟨a,b,hw,hc⟩ := witness_exists α r (h.lower.trans hsr)
  exact ⟨a,b,hw,hc,fun _ _ hs hr hp hx => witness_eq h hs hr hw hx hp hc⟩

end SFC3.Bands
