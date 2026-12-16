import ATGLocalAtlas
import ATGGlobalSupport

/-! All pivot functions on supported profiles are forced by a model.
The only global inequality below concerns the very atlas made from the
model's own period ring, lift and selected brackets. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet Spectral FC.Positive
variable {A E : Type} [CommRing A] [Field E] {q : ℕ} {v : Val E}
    {p : Period A q v} {r : Chart p} {s t : Template q}

theorem Chart.Represents.read_eq (h : r.Represents s) (h' : r.Represents t)
    {P : Gain.Profile} (hs : Supported P) (z : ℝ) (k j : ℕ) :
    (s.column P).read z k j=(t.column P).read z k j := by
  let M := pattern P q z
  have hm : M∈patterns := pattern_mem hs.sorted q z
  change prolong (s.shift M k j)=prolong (t.shift M k j)
  apply congrArg prolong
  unfold Template.shift
  split
  · next hj =>
    funext a
    exact (h M hm k hj.1 j hj.2 (a/2) (-(a/2))).unique (h' M hm k hj.1 j hj.2 _ _)
  rfl

variable {K : Type} [Field K] [NumberField K]

theorem Models.input (m : Models K) (h : SingleMark m.atlas) :
    ∃ T : Atlas K, Presented T ∧ SingleMark T :=
  ⟨m.atlas,m.presented,h⟩

theorem Models.of_single (m : Models K) (h : SingleMark m.atlas) : Law K :=
  h.law m.presented

theorem of_model (h : ∃ m : Models K, SingleMark m.atlas) : Law K := by
  obtain ⟨m,hm⟩ := h
  exact m.of_single hm

end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Chart.Represents.read_eq
#print axioms FC.Fibre.ATG.Local.Models.input
#print axioms FC.Fibre.ATG.Local.of_model
