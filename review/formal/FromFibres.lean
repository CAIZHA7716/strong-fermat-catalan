import ModelBridge
import ArchSix
import CoverIntegral
import Verified

/-! The three main covers now start with individual unaveraged height
comparisons and explicit integrals at the active marks. The existence
of these comparisons is still required. In particular the analytic
statement and the local first-order bounds are not asserted here. -/
set_option autoImplicit false
noncomputable section
namespace FC.Fibre
open Refined

def PositiveSix (k A B C : ℕ) :=
  Realized C B (outer6 A C) (Fees.fee Fees.F2) (ask6 k)

theorem six_of_positive {A B C k : ℕ} (hp : Primitive A B C)
    (he : A+B=C ∨ B+C=A) (s : PositiveSix k A B C) : Six k A B C := by
  obtain ⟨x,z,hs,hz⟩ := surface6 hp he
  unfold PositiveSix at s
  rw [hz] at s
  exact ⟨x,z,hs,s⟩

structure Outer23 : Prop where
  cover24 : ∀ a b c n : ℕ, 17 ≤ n → Primitive (a^2) (b^3) (c^n) →
    mx (a^2) (b^3) (c^n) ≤ 2*b^3 →
    ∀ t : ℤ, t.natAbs=b^3 → ((c^n:ℕ)-t:ℤ).natAbs=a^2 → All24 t (c^n) →
    TwentyFour (b^3) (c^n) t
  cover6 : ∀ a b c n : ℕ, 17 ≤ n → Primitive (a^2) (b^3) (c^n) →
    b^3<c^n → (a^2+b^3=c^n ∨ b^3+c^n=a^2) → All6 →
    PositiveSix 17 (a^2) (b^3) (c^n)

theorem sources23 (s : Outer23) : Sources23 where
  cover24 := by
    intro a b c n hn hp hm t hb ha hall
    exact Fibre.read24 (by omega : 13≤n) (s.cover24 a b c n hn hp hm t hb ha hall)
  cover6 := by
    intro a b c n hn hp hb he hall
    exact Fibre.read6 hn (six_of_positive hp he (s.cover6 a b c n hn hp hb he hall))

end FC.Fibre

namespace FC
theorem from_fibres (lit : Literature) (tr : Trace.FNS)
    (pq : Fibre.OuterPQ) (fs : Refined.Sources46) (s : Fibre.Outer23) : Strong :=
  from_sources lit tr (Fibre.sourcesPQ pq) fs (Fibre.sources23 s)

end FC
#print axioms FC.Fibre.sourcesPQ
#print axioms FC.Fibre.sources23
#check FC.from_fibres
#print axioms FC.from_fibres
