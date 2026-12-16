import ATGEisen
import RootSystemD
import RootSystemX
import RootSystemGauss
import RootSystemOctic

/-! Field-level input for all four auxiliary covers. D uses the
shifted pair from the same template at the dyadic triple. The octic
mark uses the Euclidean metric on the actual row. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG
open Jet Spectral
variable {K : Type} [Field K] [NumberField K] {A B N z : ℕ}

theorem Law.double (h : Law K) (r : D.Root K B N) (hp : D.Input A B N) :
    r.available (Finite.withExtra K B N A) := by
  have hn : ∀ i, r.data.R i≠0 := by
    intro i
    change r.R≠0
    intro hh
    have hy : r.Y=0 := by rw [D.Root.Y,←r.hr,hh];norm_num
    have h₀ := r.product hp
    rw [hy,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at h₀
    exact hp.hp.1.ne' (by exact_mod_cast h₀)
  obtain ⟨T,hl,hg⟩ := h
  refine ⟨evaluate T Gain.d5,?_,globalEisen r.data B N A (D.menu B N)
    (D.free N) hn Positive.supported_d5 hg⟩
  intro q hq l het
  obtain ⟨E,inst,J,hj⟩ := hl q hq l het
  refine ⟨E,inst,J,?_⟩
  intro a ha
  have hh := hj (Choice.chart a) (Choice.integral ha).1 Gain.d5 Positive.supported_d5
  exact D.of_template (t:=T q l (Choice.chart a)) hq ha hh.1 (fun _ => hh.2.1)
    (fun he _ => hh.2.2 he rfl) rfl

theorem Law.oct (h : Law K) (r : Octic.Root K B z) :
    r.available (Finite.places K B (z^4)) := by
  obtain ⟨T,hl,hg⟩ := h
  let v : Octic.Evaluator K := fun q l a =>
    value T Gain.f3 q l (Octic.chart a) (Octic.weight B q a) (Octic.fee a)
  refine ⟨v,?_,?_⟩
  · intro q hq l het
    obtain ⟨E,inst,J,hj⟩ := hl q hq l het
    refine ⟨E,inst,J,?_⟩
    intro a ha
    have hh := hj (Octic.chart a) ha.integral.1 Gain.f3 Positive.supported_f3
    exact Octic.of_template (T:=T q l (Octic.chart a)) hq ha hh.1 (fun _ => hh.2.1) rfl
  · intro hi pick hp
    let y (q l : ℕ) := Octic.chart (pick q l)
    let u (q l : ℕ) := Octic.weight B q (pick q l)
    let S (q l : ℕ) := Octic.fee (pick q l)
    have ha : admissible .euclid Gain.f3 r.X r.Y y u S := by
      refine ⟨(Finite.places K B (z^4)).p.S,?_⟩
      intro q hq l het
      obtain ⟨_,h₁,h₂,h₃,h₄⟩ := hp q hq l het
      exact ⟨h₁,h₂,h₃,euclidDirection Gain.f3 h₄ _⟩
    rw [Finite.places,euclidHeight]
    exact hg _ Positive.supported_f3 .euclid r.X r.Y hi y u S ha

theorem Principle.d (h : Principle) : D.Roots.Source := by
  intro A B C hp hc
  exact (h (D.Roots.field B C)).double (D.Roots.canonical B C) hp

theorem Principle.octic (h : Principle) : Octic.Roots.Source := by
  intro x z y n hn hp hall U hu i
  exact (h (Octic.Roots.field (y^n) z)).oct ((Octic.Roots.canonical hp.hz hu).mark hp.hz i)

theorem Principle.x (h : Principle) : X.Roots.Source := by
  intro n A B C hp r hi hn
  let u := X.Roots.canonical r hp
  exact (h (X.Roots.field r)).eisen u.data A B C (X.menu A) (fun _ => False)
    (u.nonzero hp) Positive.supported_f

theorem Principle.gauss (h : Principle) : Gauss.Roots.Source := by
  intro x y z hp he h₂ h₃ P hn
  let s := Gauss.Roots.system P hp he
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  exact (h (Gauss.Roots.field P)).eisen s.rows (y^5) (z^6) 1
    (Gauss.menu y) (fun _ => False) (fun _ => s.f.m_ne hz) Positive.supported_d5

end FC.Fibre.ATG
#print axioms FC.Fibre.ATG.Principle.d
#print axioms FC.Fibre.ATG.Principle.x
#print axioms FC.Fibre.ATG.Principle.octic
#print axioms FC.Fibre.ATG.Principle.gauss
