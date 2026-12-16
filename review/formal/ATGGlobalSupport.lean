import ATGGlobal
import ATGGlobalChart
import ATGGlobalPivot
import ATGLocal

/-! The finite support of the actual gains is now a conclusion.
The only global input is the numerical comparison of H for one mark.
All local witnesses belong to the very same atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG
open Jet Spectral Filter FeeBridge
variable {K : Type} [Field K] [NumberField K] {X Y : K} {P : Gain.Profile}
  {T : Atlas K}

namespace H

theorem large : ∀ᶠ v : Site K in cofinite, 5≤rational v := by
  have hf : Function.HasFiniteSupport (fun v : Site K => if rational v<5 then (1:ℝ) else 0) := by
    apply finite _ (Finset.range 5)
    intro v hv
    rw [ite_eq_right (fun h => hv (Finset.mem_range.mpr h))]
  rw [eventually_cofinite]
  apply hf.subset
  intro v hv
  exact (ite_eq_left (lt_of_not_ge hv)).trans_ne one_ne_zero

theorem Data.finite_gain (d : Data X Y) (h : Local.Presented T)
    (hs : Positive.Supported P) (hn : nonrational X Y) :
    Function.HasFiniteSupport (d.localGain T P) := by
  have hw : ∀ᶠ v in cofinite, d.w v=0 := eventually_cofinite.mpr d.support
  apply (eventually_cofinite (p:=fun v => d.localGain T P v=0)).mp
  filter_upwards [large,hw,d.eventually_chart hn] with v h₅ hz hy
  obtain ⟨E,inst,j,A,ringA,domA,p,hr⟩ := h (rational v) v.1.prop (label v) (label_mem v)
  have he : Regular (Finite.val K (rational v) (label v)) (d.y v) := by
    rw [label_val]
    exact hy
  obtain ⟨r,_,hD,ht⟩ := hr (d.y v) he.ge
  have hd : Ge j.w r.D 0 := by rw [hD];exact he.diff j
  rw [localGain,hz]
  exact idle hs hd ht v.1.prop h₅

end H

def SingleMark (T : Atlas K) :=
  ∀ P, Positive.Supported P → ∀ (g : Metric) (X Y : K), nonrational X Y →
    ∀ d : H.Data X Y, (∑' v, H.mass v*d.localGain T P v) ≤
      H.mark P (H.projective g X Y) + (CP (rev P)+H.opposite P)/2 +
        ∑' v, H.mass v*d.cost g P v

theorem SingleMark.input (s : SingleMark T) (h : Local.Presented T) : Hinput T := by
  intro P hs g X Y hn d
  exact ⟨d.finite_gain h hs hn,s P hs g X Y hn d⟩

theorem SingleMark.globalLaw (s : SingleMark T) (h : Local.Presented T) : ATG.globalLaw T :=
  (s.input h).globalLaw

theorem SingleMark.law (s : SingleMark T) (h : Local.Presented T) : Law K :=
  Local.law h (s.globalLaw h)

end FC.Fibre.ATG
#check FC.Fibre.ATG.SingleMark.law
#print axioms FC.Fibre.ATG.H.Data.finite_gain
#print axioms FC.Fibre.ATG.SingleMark.globalLaw
#print axioms FC.Fibre.ATG.SingleMark.law
