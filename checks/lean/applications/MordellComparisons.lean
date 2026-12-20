import MordellDenominator
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
Two directional logarithmic comparisons suffice for the explicit
Mordell bounds. Only these comparisons from the paper are inputs.
-/
set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 5000
namespace SFC12.Denom
open Real

def Comparisons : Prop :=
  ∀ A B C R U : ℕ, FC.Primitive A B C → 0 < R → 0 < U →
    Outside 2 R A → Outside 3 R B → Outside 6 R C → Outside 12 (R*U) C →
    let H := log (max A (max B C) : ℕ)
    1.15902*log B < H+205.1+52*(10/31)*log R+12*(10/31)*log U ∧
    1.29102*log C < H+448.6+93*(10/31)*log R+
      (12*(10/31)+6*(1.29102-1.15902))*log U

theorem combine {H b c r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hb : 1.15902*b < H+205.1+52*(10/31)*r+12*(10/31)*u)
    (hd : 1.29102*c < H+448.6+93*(10/31)*r+(12*(10/31)+6*(1.29102-1.15902))*u)
    (he : H ≤ log 2+b ∨ H ≤ log 2+c) :
    H < 2230*log 2 + 106*r + 25*u ∧ 2*c < 4460*log 2 + 210*r + 45*u := by
  rcases he with e|e
  · constructor <;> linarith only [hr,hu,hb,hd,e,log_two_gt_d9]
  · constructor <;> linarith only [hr,hu,hd,e,log_two_gt_d9]

theorem to_nat {m R U i j k : ℕ} (hm : 0 < m) (hr : 0 < R) (hu : 0 < U)
    (hl : log m < i*log 2 + j*log R + k*log U) : m < 2^i * R^j * U^k := by
  have e : log m < log ((2:ℝ)^i * R^j * U^k) := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow,log_pow]
    exact hl
  have t := (log_lt_log_iff (by positivity) (by positivity)).mp e
  exact_mod_cast t

theorem six_of_comparisons (comp : Comparisons) : SixLoss := by
  intro A B C R U h hr hu h2 h3 h6 h12
  obtain ⟨hb,hd⟩ := comp A B C R U h hr hu h2 h3 h6 h12
  obtain ⟨ha',hb',hc',_,_,_,he⟩ := h
  let M := max A (max B C)
  have e : M ≤ 2*B ∨ M ≤ 2*C := by
    unfold M
    omega
  have hm : 0 < M := lt_of_lt_of_le ha' (le_max_left _ _)
  have hr' : 0 ≤ log R := log_nonneg (by exact_mod_cast hr)
  have hu' : 0 ≤ log U := log_nonneg (by exact_mod_cast hu)
  have he' : log M ≤ log 2+log B ∨ log M ≤ log 2+log C := by
    rw [← log_mul (by norm_num) (by positivity : (B:ℝ) ≠ 0),
        ← log_mul (by norm_num) (by positivity : (C:ℝ) ≠ 0)]
    rcases e with t|t
    · exact Or.inl (log_le_log (by positivity) (by exact_mod_cast t))
    · exact Or.inr (log_le_log (by positivity) (by exact_mod_cast t))
  obtain ⟨hm',hc''⟩ := combine hr' hu' hb hd he'
  refine ⟨to_nat (i := 2230) (j := 106) (k := 25) hm hr hu ?_,
    to_nat (i := 4460) (j := 210) (k := 45) (by positivity : 0 < C^2) hr hu ?_⟩
  · norm_num only [Nat.cast_ofNat]
    exact hm'
  · rw [Nat.cast_pow, log_pow]
    norm_num only [Nat.cast_ofNat]
    exact hc''

theorem denominator (comp : Comparisons) {D X Y : ℤ} {Z : ℕ}
    (hD : D ≠ 0) (hZ : 0 < Z) (hc : X.natAbs.Coprime Z)
    (eq : Y^2 = X^3 + D*(Z:ℤ)^6) :
    Z^4 < 2^1500 * missed D.natAbs Z^70 * singles Z^15 :=
  mordell_bound (six_of_comparisons comp) hD hZ hc eq

theorem exponent (comp : Comparisons) {D X Y : ℤ} {z k : ℕ}
    (hD : D ≠ 0) (hz : 2 ≤ z) (hk : 2 ≤ k) (hc : X.natAbs.Coprime (z^k))
    (eq : Y^2 = X^3 + D*↑(z^k:ℕ)^6) :
    2^(4*k) < 2^1500 * radical D.natAbs^70 :=
  exponent_bound (six_of_comparisons comp) hD hz hk hc eq

end SFC12.Denom
#print SFC12.Denom.Comparisons
#check SFC12.Denom.six_of_comparisons
#check SFC12.Denom.denominator
#check SFC12.Denom.exponent
#print axioms SFC12.Denom.combine
#print axioms SFC12.Denom.six_of_comparisons
#print axioms SFC12.Denom.denominator
#print axioms SFC12.Denom.exponent
