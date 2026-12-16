import ATGGlobalFlags

/-! The single-mark specialization of H, equation W-capped, with the
all-positive reflection sign permitted immediately after Theorem E.
The comparison itself and the finite-support assertion for the gains
are the external input. Slot scaling, both metrics, grouping by prime,
and moving the entire finite flag cost to the left are conclusions. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG
open Jet Spectral FeeBridge

variable {K : Type} [Field K] [NumberField K] {T : Atlas K}

def Hinput (T : Atlas K) :=
  ∀ P, Positive.Supported P → ∀ (g : Metric) (X Y : K), nonrational X Y →
    ∀ d : H.Data X Y, Function.HasFiniteSupport (d.localGain T P) ∧
      (∑' v, H.mass v*d.localGain T P v) ≤
        H.mark P (H.projective g X Y) + (CP (rev P)+H.opposite P)/2 +
          ∑' v, H.mass v*d.cost g P v

theorem Hinput.globalLaw (src : Hinput T) : ATG.globalLaw T := by
  intro P hs g X Y hn y u S ha
  obtain ⟨d,hd⟩ := H.chooseData ha
  obtain ⟨hf,h⟩ := src P hs g X Y hn d
  have h₁ : Summable (fun v => H.mass v*d.localGain T P v) :=
    summable_of_hasFiniteSupport (hf.mul_right H.mass)
  have h₂ : Summable (fun v => H.mass v*d.cost g P v) :=
    summable_of_hasFiniteSupport (d.finite_cost g P)
  have hh := H.collect_sum (h₁.sub h₂)
  rw [h₁.tsum_sub h₂] at hh
  have he : H.collect (fun v => H.mass v*d.localGain T P v - H.mass v*d.cost g P v) =
      term (Finite.finitePlaces K 1 1 1) P
        (fun q l => value T P q l (y q l) (u q l) (S q l)) := by
    have hd' : (fun v => H.mass v*d.localGain T P v - H.mass v*d.cost g P v) =
        fun v : H.Site K => H.mass v * H.pull (fun q l =>
          value T P q l (y q l) (u q l) (S q l) - oneCharge (rev P) q/2) v :=
      funext (H.account T d hd)
    rw [hd']
    funext q
    exact H.grouped _ _
  rw [he] at hh
  refine ⟨hh.summable,fun _ => 1,measurable_const,fun _ _ => by norm_num,?_⟩
  rw [hh.tsum_eq]
  rw [H.mark_eq,H.projective_eq,H.opposite_eq] at h
  exact sub_le_iff_le_add.mpr h

theorem law_of_Hinput (localOutput : localLaw T) (globalInput : Hinput T) : Law K :=
  ⟨T,localOutput,globalInput.globalLaw⟩

end FC.Fibre.ATG
#check FC.Fibre.ATG.Hinput.globalLaw
#print axioms FC.Fibre.ATG.Hinput.globalLaw
#print axioms FC.Fibre.ATG.law_of_Hinput
