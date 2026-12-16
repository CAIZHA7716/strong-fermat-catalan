import RootSystem24
import NumberFieldFinite

/-! All underlying data for the spectral comparison on the 24 marks are
fixed. Neither the number field, the places, the weights nor the labeled
roots have to be supplied as independent witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FC.Fibre.Project24.Roots
open Refined

def Actual (t : ℤ) (B N : ℕ) : Prop :=
  let u := canonical ((t:ℚ)/N)
  OnRoots (Spectral.Finite.places (subfield ((t:ℚ)/N)) B N) u.z (u.z^2) u.X

theorem Actual.canonical_data {t : ℤ} {B N : ℕ} (h : Actual t B N) :
    OnCanonical t B N := by
  let s := Spectral.Finite.places (subfield ((t:ℚ)/N)) B N
  exact ⟨s.p,s.v,s.normalized,s.positive,h⟩

theorem Actual.realization {t : ℤ} {B N : ℕ} (h : Actual t B N) :
    Realization t B N := toRealization h.canonical_data

theorem actual_source {k : ℕ}
    (src : ∀ a b c n : ℕ, k≤n → Primitive (a^2) (b^3) (c^n) →
      mx (a^2) (b^3) (c^n) ≤ 2*b^3 →
      ∀ t : ℤ, t.natAbs=b^3 → (((c^n:ℕ):ℤ)-t).natAbs=a^2 →
        Actual t (b^3) (c^n)) : Source k :=
  fun a b c n hn hp hm t ht he => (src a b c n hn hp hm t ht he).realization

end FC.Fibre.Project24.Roots
#print axioms FC.Fibre.Project24.Roots.Actual.realization
#print axioms FC.Fibre.Project24.Roots.actual_source
