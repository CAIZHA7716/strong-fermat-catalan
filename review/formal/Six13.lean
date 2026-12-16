import Six13Spectrum
import Six13Field

/-! Six-point height descent at exponent 13, under the common
geometric principle. No comparison of B with C is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace FC.Fibre.Six13
open Refined Spectral
variable {a b c : ℕ}

theorem comparison (h : ATG.Principle) (hp : Primitive (a^2) (b^3) (c^13))
    (hn : a^2+c^13=b^3 → Thirteen.Negative a c) :
    D6 13 (a^2) (b^3) (c^13) := by
  let u := Roots.canonical a (b^3) (c^13)
  let K := Roots.field a (b^3) (c^13)
  let s := Finite.withExtra K (c^13) (b^3) 1
  exact u.read s ⟨hp⟩ hn ((h K).eisen u.sidesAt _ _ _ (menu (c^13)) (fun _ => False)
    (fun _ => u.right_ne ⟨hp⟩) Positive.supported_f2)

theorem cover6plus (h : ATG.Principle) (a b c : ℕ)
    (hp : Primitive (a^2) (b^3) (c^13)) (he : a^2+b^3=c^13 ∨ b^3+c^13=a^2)
    (_hall : All6) : D6 13 (a^2) (b^3) (c^13) := by
  apply comparison h hp
  intro hneg
  have ha := hp.1
  have hc := hp.2.2.1
  exfalso
  omega

theorem cover6minus (h : ATG.Principle) (a b c : ℕ)
    (hp : Primitive (a^2) (b^3) (c^13)) (_he : a^2+c^13=b^3)
    (hn : Thirteen.Negative a c) : D6 13 (a^2) (b^3) (c^13) :=
  comparison h hp (fun _ => hn)

theorem shape_or_comparison (h : ATG.Principle) (hp : Primitive (a^2) (b^3) (c^13)) :
    (a^2+c^13=b^3 ∧ Thirteen.Shape c) ∨ D6 13 (a^2) (b^3) (c^13) := by
  by_cases he : a^2+c^13=b^3
  · have ha : 0<a := (show Input a (b^3) (c^13) from ⟨hp⟩).apos
    have hc : 0<c := by
      have hu := hp.2.2.1
      by_contra! hz
      simp [show c=0 by omega] at hu
    exact (Thirteen.shape_or_negative ha hc).imp (fun hs => ⟨he,hs⟩)
      (cover6minus h a b c hp he)
  exact Or.inr (comparison h hp (fun e => (he e).elim))

theorem bound (h : ATG.Principle) (hp : Primitive (a^2) (b^3) (c^13)) :
    (a^2+c^13=b^3 ∧ Thirteen.Shape c) ∨
      (0.174*lg (c^13) < ht (a^2) (b^3) (c^13)/6 + 0.46645) := by
  refine (shape_or_comparison h hp).imp_right fun d => ?_
  obtain ⟨s⟩ := d6_ledger (n:=13) (k:=13) (c:=c) (Or.inl rfl) le_rfl d
  have hh := s.combine (by decide)
  simp only [Local6.rate,show (13:ℕ)≠17 by decide,ite_false] at hh
  linarith only [hh,fee6_bound]

end FC.Fibre.Six13
#print axioms FC.Fibre.Six13.cover6plus
#print axioms FC.Fibre.Six13.cover6minus
#print axioms FC.Fibre.Six13.bound
