import ATGMarkLimit
import ATGMarkSixLimit

/-! The six-periodic scalar trace provides an alternative to assuming
the null-profile estimate. No use of the signed-profile or shifted
carry estimate from H is made in this scalar step. -/
set_option autoImplicit false
noncomputable section
namespace FC.Fibre.ATG
open Jet

variable {K : Type} [Field K] [NumberField K] {T : Atlas K}

theorem Stages.stable_of_beta (h : Stages T) (ha : Local.Presented T)
    (ht : H.Six.BetaIdentity) : StableMark T :=
  h.from_small ha (H.Six.small ht)

theorem Stages.canonical_of_beta [IsGalois ℚ K] (h : Stages (Local.Cp.atlas K))
    (ht : H.Six.BetaIdentity) : SingleMark (Local.Cp.atlas K) :=
  (h.stable_of_beta (Local.Cp.presented K) ht).canonical

end FC.Fibre.ATG
#print axioms FC.Fibre.ATG.Stages.stable_of_beta
#print axioms FC.Fibre.ATG.Stages.canonical_of_beta
