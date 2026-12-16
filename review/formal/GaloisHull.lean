import RootSystem24Field

/-! A finite Galois field for any rational polynomial. Coercion to
the chosen subfield of ℂ preserves the specified generators. -/
set_option autoImplicit false
noncomputable section
namespace FC.Fibre
open Polynomial

def hull (f : Polynomial ℚ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (f.rootSet ℂ)

namespace hull
variable (f : Polynomial ℚ)
instance split : IsSplittingField ℚ (hull f) f :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance fd : FiniteDimensional ℚ (hull f) := IsSplittingField.finiteDimensional _ f
instance nf : NumberField (hull f) := NumberField.mk

instance normal : IsGalois ℚ (hull f) := by
  let _ : _root_.Normal ℚ (hull f) := _root_.Normal.of_isSplittingField f
  exact IsGalois.mk

theorem mem (h : f≠0) {x : ℂ} (hx : aeval x f=0) : x∈hull f :=
  IntermediateField.subset_adjoin ℚ (f.rootSet ℂ) (mem_rootSet.mpr ⟨h,hx⟩)

end hull
end FC.Fibre
#print axioms FC.Fibre.hull.normal
#print axioms FC.Fibre.hull.mem
