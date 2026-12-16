import ATGMarkEmbeddings

/-! A concrete joint matrix at every site. Embeddings run over an actual number field. A local generator of its different is chosen simultaneously over each rational prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet NumberField Ideal

namespace Discriminant
variable {L : Type} [Field L] [NumberField L] {q e : ℕ}


variable {K : Type} [Field K] [NumberField K]

theorem siteNormal (v : Site K) : Normal (siteRing v).v (rational v) := by
  intro a ha
  rw [←map_natCast (siteRing v).φ,(siteRing v).compatible]
  exact Spectral.Finite.normalized K v.1.prop (label v) a ha

def make (v : Site K) (he : Module.finrank ℚ L=e) : Mix v e (abs L) := by
  letI : Fact (rational v).Prime := ⟨v.1.prop⟩
  letI : CharZero (siteRing v).E := inferInstanceAs (CharZero ℂ_[rational v])
  letI : IsAlgClosed (siteRing v).E := inferInstanceAs (IsAlgClosed ℂ_[rational v])
  let σ := embeddings L (siteRing v).E he
  let g := Classical.choice (exists_generator L (q:=rational v) v.1.prop)
  exact {
    U := basisMatrix he σ
    w := fun _ => parameter g σ
    basis := matrix_val he σ (siteNormal v)
    parameters := fun _ => parameter_val v.1.prop g σ (siteNormal v)
  }

end Discriminant

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Discriminant.siteNormal
#print axioms FC.Fibre.ATG.H.Power.Discriminant.make
