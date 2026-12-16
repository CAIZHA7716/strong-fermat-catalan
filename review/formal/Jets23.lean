import JetSystem24
import SixJets
import IndependentCases

/-! The (2,3,n) height chain from the spectral systems. The two
systems are used in complementary ranges. The exponent-13 extension
below concerns the 24-point comparison alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre
open Refined

namespace Project24

def JetSource (k : ℕ) : Prop :=
  ∀ a b c n : ℕ, k≤n → Primitive (a^2) (b^3) (c^n) →
    mx (a^2) (b^3) (c^n) ≤ 2*b^3 →
    ∀ t : ℤ, t.natAbs=b^3 → (((c^n:ℕ):ℤ)-t).natAbs=a^2 →
      ∃ (K : Subfield ℂ) (s : System K t (b^3) (c^n)),
        s.onSupport ∧ s.offSupport ∧ s.spectral

theorem tests {k : ℕ} (src : JetSource k) (hk : 13≤k)
    (a b c n : ℕ) (hn : k≤n) (hp : Primitive (a^2) (b^3) (c^n))
    (hm : mx (a^2) (b^3) (c^n) ≤ 2*b^3)
    (t : ℤ) (ht : t.natAbs=b^3) (heq : (((c^n:ℕ):ℤ)-t).natAbs=a^2)
    (hall : All24 t (c^n)) :
    Test.Admits (b^3) (c^n) (arch24 t (c^n)) (Fees.fee Fees.F) Test.t24 := by
  obtain ⟨K,s,hs,ho,sp⟩ := src a b c n hn hp hm t ht heq
  exact s.provideTests (hk.trans hn) hp ht heq hall hs ho sp

end Project24

structure Jets23 : Prop where
  high : Project24.JetSource 17
  low : Six.JetSource

theorem Jets23.test (s : Jets23) : Test.Source23 where
  cover24 := Project24.tests s.high (by decide)
  cover6 := Six.tests s.low

theorem Jets23.outer (s : Jets23) : Outer23 := Test.outer23 s.test

theorem Jets23.height (s : Jets23) {a b c n : ℕ}
    (hn : 17≤n) (hp : Primitive (a^2) (b^3) (c^n)) :
    max (b^3) (c^n) < 2^(if n=17 then 258 else 221 : ℕ) ∧
    mx (a^2) (b^3) (c^n) < 2^(if n=17 then 259 else 222 : ℕ) :=
  Cases.sharp s.outer hn hp

theorem Jets23.prime (s : Jets23) (f : Trace.FNS) {n a b c : ℕ}
    (hn : 17≤n) (pr : n.Prime) (hc : 2≤c) :
    ¬ Primitive (a^2) (b^3) (c^n) :=
  Cases.prime s.outer f hn pr hc

theorem Jets23.twentyFive (s : Jets23) (ed : Forms.EdwardsProjection)
    {a b c : ℕ} (hc : 2≤c) : ¬ Primitive (a^2) (b^3) (c^25) :=
  Cases.twentyFive s.outer ed hc

end FC.Fibre
#check FC.Fibre.Jets23.height
#print axioms FC.Fibre.Jets23.outer
#print axioms FC.Fibre.Jets23.height
#print axioms FC.Fibre.Jets23.prime
#print axioms FC.Fibre.Jets23.twentyFive
