import ATGMarkPresent
import ATGMarkSix
import Beta13Pass
import SignedApplication

/-! Explicit sufficient finite input for the two-cover argument.
The six-periodic limit and the local period presentations are theorems.
The sampled comparison and its simultaneous error bound remain inputs. -/
set_option autoImplicit false
noncomputable section
namespace FC.Fibre.ATG
open H

def FiniteComparisons : Prop := ∀ L : Subfield ℂ,
  ∀ [NumberField L] [IsGalois ℚ L], H.Power.Presentations L

theorem FiniteComparisons.geometric (h : FiniteComparisons) : Geometric := by
  have hid : Six.BetaIdentity :=
    ⟨Six.Beta.b,Six.Beta.z,Six.Beta.beta_lim,Six.Beta.deriv_lim,Six.Beta.real_identity⟩
  intro L _ _
  exact Local.Cp.input L ((h L).stages.canonical_of_beta hid)

end FC.Fibre.ATG
#print axioms FC.Fibre.ATG.FiniteComparisons.geometric
