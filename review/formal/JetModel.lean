import PoleSum
import RationalPlace

/-! The signed ratio and the local data at one finite place. The
sixth-root index set is parametrized in each of the four blocks.
Only the product identity, the coordinate rule and the normalization
of the valuation are needed on the pole side. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Jet
open Fibre Fibre.Test Gain Refined

theorem other_zero {B C q : ℕ} (hq : q.Prime) (h : B.gcd C=1)
    (hc : C.factorization q≠0) : B.factorization q=0 := by
  have hq' : q∣C := Classical.byContradiction fun he => hc (Nat.factorization_eq_zero_of_not_dvd he)
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hb
  have ht := Nat.dvd_gcd hb hq'
  rw [h] at ht
  exact hq.ne_one (Nat.dvd_one.mp ht)

structure View (K E : Type) [Field K] [Field E] [CharZero K] (q : ℕ) (t : ℤ) (C : ℕ) where
  v : Val K
  normal : Normal v q
  j : Lift v E
  z : K
  w : K
  pair : Eisen z w
  W : Fin 4 → K
  X : Fin 4 → PairIdx 3 → K
  roots : Split4 (((t:ℚ)/C:ℚ):K) X W

namespace View
variable {K E : Type} [Field K] [Field E] [CharZero K]
    {q B C : ℕ} {t : ℤ} (a : View K E q t C) {g e : Quad → ℝ}

def readZero (g : Quad → ℝ) :=
  ∀ i : Quad, CanRead a.j f q a.z a.w (a.X i.1 i.2) (g i)

def Measured (B C q : ℕ) (g e : Quad → ℝ) :=
  ∃ σ : Equiv.Perm Quad, ∀ i, t24 q (B.factorization q) (C.factorization q) i (g (σ i)) (e (σ i))

theorem poles (hq : q.Prime) (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B)
    (h : B.gcd C=1) (hm : 13≤C.factorization q)
    (he : ∀ i, 0≤e i) (hz : a.readZero g) : Measured B C q g e := by
  have hz' := other_zero hq h (show C.factorization q≠0 by omega)
  have hu := ratio_val a.normal hb hc ht
  rw [hz',Nat.cast_zero,zero_sub] at hu
  unfold Measured
  rw [hz']
  exact pole_tests (normal_at a.normal) (rational_law a.j a.normal hq) a.pair hm hu a.roots he hz

theorem select {x b c n : ℕ} {a : View K E q t (c^n)}
    (hq : q.Prime) (hn : 13≤n) (hp : Primitive (x^2) (b^3) (c^n)) (ht : t.natAbs=b^3)
    (hpole : (c^n).factorization q≠0 → (∀ i, 0≤e i) ∧ a.readZero g)
    (hunit : (c^n).factorization q=0 → Measured (b^3) (c^n) q g e) :
    Measured (b^3) (c^n) q g e := by
  rcases order_ge hn c q with h|h
  · exact hunit h
  obtain ⟨he,hz⟩ := hpole (by omega)
  exact a.poles hq hp.2.1 hp.2.2.1 ht hp.2.2.2.2.2.1 h he hz

end View
end FC.Jet
#print axioms FC.Jet.View.select
