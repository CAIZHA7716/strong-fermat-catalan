import FourRoots
import TestMark

/-! Separate the first coefficient in the actual chart from the
two-frequency reading rule. An upper bound on loss is never fed to
the latter as data. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Jet
open Fibre.Test
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x z w : K} {h d c g e t : ℝ} {q : ℕ} {P : Gain.Profile}

def InChart (j : Lift v E) (z w x : K) (h : ℝ) :=
  ∃ y, Row z w x y ∧ Ge v y 0 ∧ Diff j y (-h)

def CanRead (j : Lift v E) (P : Gain.Profile) (q : ℕ) (z w x : K) (g : ℝ) :=
  ∀ y, Row z w x y → Ge v y 0 → ∀ h, 0≤h → Diff j y (-h) →
    Zero.Valid P q 0 (-h) g

theorem InChart.reverse (f : InChart j w z x⁻¹ h) (hx : x≠0) : InChart j z w x h := by
  obtain ⟨y,hr,hv,hd⟩ := f
  exact ⟨y,hr.reverse hx,hv,hd⟩

theorem InChart.down (f : InChart j z w x h) (ht : h≤t) : InChart j z w x t := by
  obtain ⟨y,hr,hv,hd⟩ := f
  exact ⟨y,hr,hv,hd.down (by linarith)⟩

theorem InChart.read (f : InChart j z w x h) (a : CanRead j P q z w x g)
    (hh : 0≤h) (he : t≤e) : neutral P q h t g e := by
  obtain ⟨y,hr,hv,hd⟩ := f
  exact ⟨hh,he,a y hr hv h hh hd⟩

variable [CharZero K]

theorem chart_of_diff (s : At v q) (r : RationalLaw j) (u : Eisen z w)
    (hx : Ge v x 0) (h₁ : q=3 → Eqv v (1-x) 0)
    (hd : Diff j x d) (hh : (if q=3 then (1:ℝ) else 0)/2≤h)
    (hh' : -h≤(if q=3 then (1:ℝ) else 0)/2+d) : InChart j z w x h := by
  unfold At at s
  by_cases hq : q=3
  · subst q
    simp only [ite_true,show (3:ℕ)≠2 by decide,ite_false] at s hh hh'
    exact chart_three s u r hx (h₁ rfl) (hd.down (min_le_right 0 d)) (min_le_left _ _)
      (by linarith) (by rw [← min_add_add_left];exact le_min (by linarith) hh')
  rw [ite_eq_right hq] at s hh hh'
  exact chart_unit s u hx (hd.down (by linarith)) (by linarith)

theorem chart_pos (s : At v q) (r : RationalLaw j) (u : Eisen z w)
    (hx : Eqv v x c) (hc : 0<c) (hd : Log j x d)
    (hh : (if q=3 then (1:ℝ) else 0)/2≤h)
    (hh' : -h≤(if q=3 then (1:ℝ) else 0)/2+(c+d)) : InChart j z w x h :=
  chart_of_diff s r u (hx.ge.down hc.le) (fun _ => hx.ge.one_sub hc) (hd.diff hx.ge) hh hh'

end FC.Jet
#print axioms FC.Jet.chart_pos
#print axioms FC.Jet.InChart.read
