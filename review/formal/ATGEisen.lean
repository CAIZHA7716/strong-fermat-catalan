import ATGMark

/-! A single comparison on a rationally shifted atlas covers every
Eisenstein mark. Values for different menus and profiles are read
from the same local template. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG
open Jet Spectral
variable {K I : Type} [Field K] [NumberField K] {T : Atlas K}
    {P : Gain.Profile} (r : EisenRows K I) (B N A : ℕ)
    (M : ℕ → Choice.Menu) (extra : ℕ → Prop)

def evaluate (T : Atlas K) (P : Gain.Profile) : Evaluator I K :=
  fun _ q l a => value T P q l (Choice.chart a) (Choice.weight a) (Choice.fee a)

theorem localEisen (hs : Positive.Supported P) (ht : localLaw T) :
    Local (Finite.withExtra K B N A) r.z (r.z^2) r.U P M extra (evaluate T P) := by
  intro q hq l hl
  obtain ⟨E,f,j,hj⟩ := ht q hq l hl
  refine ⟨E,f,j,?_⟩
  intro i a ha
  have h := hj (Choice.chart a) (Choice.integral ha).1 P hs
  exact Choice.of_template (t:=T q l (Choice.chart a)) hq hs ha h.1 (fun _ => h.2.1) rfl

theorem globalEisen (hr : ∀ i, r.R i≠0) (hs : Positive.Supported P) (ht : globalLaw T) :
    r.comparison (Finite.withExtra K B N A) P M extra (evaluate T P) := by
  intro i hi pick h
  let y (q l : ℕ) := Choice.chart (pick q l)
  let u (q l : ℕ) := Choice.weight (pick q l)
  let S (q l : ℕ) := Choice.fee (pick q l)
  have ha : admissible .hex P (r.X i) (r.Y i) y u S := by
    refine ⟨(Finite.withExtra K B N A).p.S,?_⟩
    intro q hq l hl
    obtain ⟨_,h₁,h₂,h₃,h₄⟩ := h q hq l hl
    exact ⟨h₁,h₂,h₃,hexDirection P h₄⟩
  rw [hexHeight r i B N A]
  exact ht P hs .hex _ _ (hexNonrational r i (hr i) hi) y u S ha

theorem Law.eisen (h : Law K) (hr : ∀ i, r.R i≠0) (hs : Positive.Supported P) :
    r.source (Finite.withExtra K B N A) P M extra := by
  obtain ⟨T,hl,hg⟩ := h
  exact ⟨evaluate T P,localEisen r B N A M extra hs hl,globalEisen r B N A M extra hr hs hg⟩

theorem Law.affine (h : Law K) {z : K} (hz : z^2+z+1=0) (X : I → K)
    (hs : Positive.Supported P) :
    Source (Finite.places K B N) z (z^2) X P M extra :=
  from_homogeneous _ hz X P M extra
    (h.eisen (Spectral.affine hz X) B N 1 M extra (fun _ => one_ne_zero) hs)

end FC.Fibre.ATG
#print axioms FC.Fibre.ATG.Law.eisen
#print axioms FC.Fibre.ATG.Law.affine
