import RootSystem12Distinct
import NumberFieldArch

/-! The spectral instance on one specified Galois field suffices. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.Project12.Roots
open Jet Infinity12
variable {A B N : ℕ} {j : ℚ}

def subfield (j : ℚ) : Subfield ℂ := (extension j).toSubfield
instance numberSubfield (j : ℚ) : NumberField (subfield j) := hull.nf _
instance galoisSubfield (j : ℚ) : IsGalois ℚ (subfield j) := hull.normal _

def canonical (j : ℚ) : Table (subfield j) j := table j

theorem canonical_injective (h : Primitive A B N) (hr : Ratio12 A B N j) :
    Function.Injective (canonical j).points :=
  (canonical j).injective (regular h hr)

theorem realize (r : Schedule) (s : Spectral.PlacesData (subfield j) B N)
    (h : let t := canonical j; OnOrbit s t.z (t.z^2) t.points r) :
    Realization r B N j := by
  let t := canonical j
  exact ⟨_,s,t.z,t.z^2,t.points,t.hzeta,t.orbit,t.opposed,h⟩

end FC.Fibre.Project12.Roots
#print axioms FC.Fibre.Project12.Roots.canonical_injective
#print axioms FC.Fibre.Project12.Roots.realize
