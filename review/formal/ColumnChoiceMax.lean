import ColumnChoiceCalc
import PositiveGainTriple

/-! Choose one actual raw value for a finite set of requests.
No maximum over a continuous interval of shifts is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FC

variable {K E : Type} [Field K] [Field E] {ν : Jet.Val K} {j : Jet.Lift ν E}
    {y : K} {P : Gain.Profile} {p w g r : ℝ} {q : ℕ} {dir : Fibre.Test.Direction}

theorem Positive.Reading.mono (h : Positive.Reading j y P p dir w g) (hr : g≤r) :
    Positive.Reading j y P p dir w r := by
  obtain ⟨s,S,ho,hu,hf,hg⟩ := h
  exact ⟨s,S,ho,hu,hf,hg.trans hr⟩

theorem Zero.Reading.mono (h : Zero.Reading j y P p g) (hr : g≤r) :
    Zero.Reading j y P p r := by
  obtain ⟨s,ho,hu,ht,hg⟩ := h
  exact ⟨s,ho,hu,ht,hg.trans hr⟩

theorem Positive.PairedReading.mono (h : Positive.PairedReading j y P q dir w g)
    (hr : g≤r) : Positive.PairedReading j y P q dir w r := by
  obtain ⟨s,S,ho,hu,ht,hf,hg⟩ := h
  exact ⟨s,S,ho,hu,ht,hf,hg.trans hr⟩

theorem Positive.TripleReading.mono (h : Positive.TripleReading j y g) (hr : g≤r) :
    Positive.TripleReading j y r := Positive.PairedReading.mono h hr

namespace Jet.Choice
variable {ι : Type*} {legal : ι → Prop} {F : ι → ℝ → Prop}

/-- First take a witness to each individual calculation, then retain
a witness attaining the maximum. F can include an arbitrary statement
that the data were obtained from a prescribed geometric construction. -/
theorem maximize (hfin : {i | legal i}.Finite) (hne : {i | legal i}.Nonempty)
    (get : ∀ i, legal i → ∃ r, F i r) :
    ∃ i r, legal i ∧ F i r ∧ ∀ a, legal a → ∃ t, F a t ∧ t≤r := by
  classical
  let _ : Fintype {i // legal i} := hfin.fintype
  obtain ⟨a,ha⟩ := hne
  let _ : Nonempty {i // legal i} := ⟨⟨a,ha⟩⟩
  have h : ∀ i : {i // legal i}, ∃ r, F i.val r := fun i => get i.val i.property
  choose f hf using h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨i.val,f i,i.property,hf i,fun b hb => ⟨f ⟨b,hb⟩,hf ⟨b,hb⟩,hi ⟨b,hb⟩ (Finset.mem_univ _)⟩⟩

theorem normed_mono (P : Gain.Profile) (q : ℕ) (hp : 0<(Gain.mass P:ℝ))
    (h : g≤r) : normed P q g ≤ normed P q r :=
  div_le_div_of_nonneg_right h (mul_nonneg hp.le (lg_ge_zero q))

theorem maximize_raw {read : ι → ℝ → Prop} (P : Gain.Profile) (q : ℕ)
    (hp : 0<(Gain.mass P:ℝ)) (hfin : {i | legal i}.Finite) (hne : {i | legal i}.Nonempty)
    (get : ∀ i, legal i → ∃ r, F i r ∧ read i (normed P q r))
    (mono : ∀ i g r, read i g → g≤r → read i r) :
    ∃ i r, legal i ∧ F i r ∧ ∀ a, legal a → read a (normed P q r) := by
  obtain ⟨i,r,hi,he,h⟩ :=
    maximize (F:=fun i t => F i t ∧ read i (normed P q t)) hfin hne get
  refine ⟨i,r,hi,he.1,?_⟩
  intro a ha
  obtain ⟨t,ht,htr⟩ := h a ha
  exact mono _ _ _ ht.2 (normed_mono P q hp htr)

end Jet.Choice
end FC
#print axioms FC.Jet.Choice.maximize
#print axioms FC.Jet.Choice.maximize_raw
