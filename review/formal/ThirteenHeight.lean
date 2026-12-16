import ThirteenTwo
import ThirteenThree
import Joint13Rules

/-! Geometric height reduction at exponent 13. It uses the common
single-mark assertion and its local models. For the exceptional six-point shape
one already has a smaller bound without the parity premise. The
finite arithmetic exclusion below the bound is a separate step. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen
open Jet Fibre Refined

theorem local_complete : LocalProof := by
  intro K E inst charK elem q a b c t v G hq hp hc ht he pairs cols
  have ha : 0<a := Nat.pos_of_ne_zero (fun e => by have hh := hp.1;simp [e] at hh)
  have hb : 0<b := Nat.pos_of_ne_zero (fun e => by have hh := hp.2.1;simp [e] at hh)
  by_cases h₂ : q=2
  · subst q
    have hC : (c^13).factorization 2=0 := by
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hc,mul_zero]
    exact at_two v jointRules hp.2.1 hp.2.2.1 ha ht he hC pairs cols
  by_cases hC : (c^13).factorization q=0
  · by_cases h₃ : q=3
    · subst q
      exact at_three jointRules v hb hp.2.2.1 ha ht he hC pairs cols
    exact good jointRules v hq h₂ h₃ hp.2.1 hp.2.2.1 ha ht he hC
      (order_ge le_rfl b q) pairs cols
  exact poles jointRules v hq h₂ hp.2.1 hp.2.2.1 ht hp.2.2.2.2.2.1 hC cols

theorem height (h : ATG.Geometric) {a b c : ℕ} (hp : Primitive (a^2) (b^3) (c^13))
    (hc : ¬2∣c) : c<2^35 := from_local local_complete h hp hc

def Parity := ∀ (a : ℕ) (y z : ℤ), Papers.signed 13 a y z → 2≤z.natAbs → ¬2∣z.natAbs

def Bounded := ∀ (a : ℕ) (y z : ℤ), Papers.signed 13 a y z →
    2≤z.natAbs → ¬2∣z.natAbs → z.natAbs<2^35 → False

theorem from_bounded (h : ATG.Geometric) (h₇ : Covers 2 3 7) (odd : Parity) (small : Bounded) :
    Covers 2 3 13 := by
  intro a b c hp
  by_cases hc : 2≤c
  · obtain ⟨y,z,hs,rfl,rfl⟩ := Papers.odd_sign (by decide : Odd 13) hp
    have hodd := odd _ _ _ hs hc
    exact (small _ _ _ hs hc hodd (height h hp hodd)).elim
  have h1 : c=1 := by
    have hz := hp.2.2.1
    by_contra! he
    simp [show c=0 by omega] at hz
  subst c
  simpa only [one_pow] using h₇ a b 1 (by simpa only [one_pow] using hp)

end FC.Thirteen
#check FC.Thirteen.height
#print axioms FC.Thirteen.local_complete
#print axioms FC.Thirteen.height
#print axioms FC.Thirteen.from_bounded
