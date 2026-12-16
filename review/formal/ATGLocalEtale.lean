import ATGLocalSquare
import Mathlib.RingTheory.Etale.Field

/-! Algebraic coordinates lift uniquely to the first thickening.
For number fields this follows by composing the formally étale maps
ℤ → ℚ and ℚ → K. This argument needs no choice of primitive element. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Fibre.ATG.Local.Thick
open Jet
open scoped nonZeroDivisors
variable {A C E : Type} [CommRing A] [CommRing C] [Field E]
    {q : ℕ} {v : Val E} {p : Period A q v} (T : Thick p C)
    {K : Type} [Field K] [NumberField K]

theorem etale (K : Type) [Field K] [NumberField K] :
    Algebra.FormallyEtale ℤ K := by
  have : Algebra.FormallyEtale ℤ ℚ := Algebra.FormallyEtale.of_isLocalization ℤ⁰
  have : Algebra.FormallyEtale ℚ K := Algebra.FormallyEtale.of_isSeparable ℚ K
  exact Algebra.FormallyEtale.comp ℤ ℚ K

theorem unique_lift (φ : K →+* E) :
    ∃! α : K →+* C, ∀ x, T.res (α x)=φ x := by
  have := etale K
  let g := T.res.toIntAlgHom
  have hg : Function.Surjective g := T.surj
  have hn : IsNilpotent (RingHom.ker g.toRingHom) := T.nil
  let f := Algebra.FormallySmooth.liftOfSurjective φ.toIntAlgHom g hg hn
  have he : ∀ x, T.res (f x)=φ x :=
    Algebra.FormallySmooth.liftOfSurjective_apply φ.toIntAlgHom g hg hn
  refine ⟨f.toRingHom,he,?_⟩
  intro β hβ
  have h : β.toIntAlgHom=f :=
    Algebra.FormallyUnramified.ext' T.res T.nil _ _ (fun x => (hβ x).trans (he x).symm)
  exact congrArg AlgHom.toRingHom h

def algebraic (φ : K →+* E) : K →+* C := Classical.choose (T.unique_lift φ).exists

theorem res_algebraic (φ : K →+* E) (x : K) : T.res (T.algebraic φ x)=φ x :=
  Classical.choose_spec (T.unique_lift φ).exists x

end FC.Fibre.ATG.Local.Thick
#print axioms FC.Fibre.ATG.Local.Thick.etale
#print axioms FC.Fibre.ATG.Local.Thick.unique_lift
