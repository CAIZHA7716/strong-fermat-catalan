import ATGLocalPresentation
import ATGLocalLast

/-! From a single period-ring presentation at each place to all three
families of rational output equations in the field-level local law. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet Spectral
variable {K : Type} [Field K] [NumberField K] {T : Atlas K}

theorem Presented.localLaw (h : Presented T) : ATG.localLaw T := by
  intro q hq l hl
  obtain ⟨E,inst,j,A,ringA,domA,p,hr⟩ := h q hq l hl
  have hv := prime_value hq j
  refine ⟨E,inst,j,?_⟩
  intro y hy P hs
  obtain ⟨r,hY,hD,ht⟩ := hr y hy
  dsimp only
  rw [← hD,← hY]
  exact ⟨ht.rows (p.xi_ne hq hv) hs,fun _ => ht.upper hq hv hs,
    fun _ _ => ht.shifted hq hv hs⟩

theorem law (h : Presented T) (hg : globalLaw T) : Law K :=
  ⟨T,h.localLaw,hg⟩

end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Presented.localLaw
#print axioms FC.Fibre.ATG.Local.law
