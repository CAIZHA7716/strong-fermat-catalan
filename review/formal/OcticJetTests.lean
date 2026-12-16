import OcticJetHeight
import Tests46
import PositiveGainZero

/-! Convert the actual linear coordinates to the fixed local test t8.
The same raw gain is used in the global comparison and the reading. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.Octic
open Jet Gain Mark

variable {K E : Type} [Field K] [Field E] {v : Val K} {x z B q : ℕ} {g : ℝ}

namespace Root
variable (r : Root K B z)

def AxisRow (s : K) := (r.X≠0 ∧ s*r.X=r.Y) ∨ (r.Y≠0 ∧ s*r.Y=r.X)
def SlopeRow (s : K) := r.X≠0 ∧ (s*r.X=r.X-r.Y ∨ s*r.X=r.X+r.Y)

def Neutral (j : Lift v E) (q : ℕ) (g : ℝ) := ∀ s, r.AxisRow s → Ge v s 0 →
  Zero.Reading j s f3 q g

def Active (j : Lift v E) (q : ℕ) (g : ℝ) :=
  (∀ s, r.AxisRow s → Ge v s (m q B/2) →
    Positive.Reading j s f3 q .axis (first.s.wt+(m q B-7)*step.s.wt) g) ∧
  (∀ s, r.SlopeRow s → Ge v s (m q B/2) →
    Positive.Reading j s f3 q .slope (first.l.wt+(m q B-7)*step.l.wt) g)

def Sample (v : Val K) (q : ℕ) (g : ℝ) :=
  ∃ (E : Type) (_ : Field E) (j : Lift v E),
    if m q B=0 then r.Neutral j q g else r.Active j q g

variable [CharZero K]

theorem zero_test (h : Input x z B) (hv : Place v q) (hq : q.Prime)
    (hb : m q B=0) (hr : r.Sample v q g) (i : PairIdx 4) (t : ℕ) :
    Test.t8 q (B.factorization q) ((z^4).factorization q) i g (adjust q t) := by
  obtain ⟨E,inst,j,hs⟩ := hr
  rw [ite_eq_left hb] at hs
  obtain ⟨s,ha,hc,hd⟩ := r.zero h hv hq hb
  have hz := (hs s ha hc).valid (by exact_mod_cast hq.two_le) Positive.supported_f3 hc
    (hd j) le_rfl (neg_nonpos.mpr (loss_nonneg q z))
  have hn : B.factorization q=0 := by unfold m at hb;exact_mod_cast hb
  by_cases h2 : q=2
  · subst q
    simpa [Test.t8,Test.neutral,loss,m,adjust,e] using
      (show 0≤loss 2 z ∧ 1/4≤adjust 2 t ∧ Zero.Valid f3 (2:ℕ) 0 (-(loss 2 z)) g from
        ⟨loss_nonneg _ _,le_rfl,hz⟩)
  · simp only [Test.t8,h2,hn,ite_false,ite_true]
    exact ⟨le_rfl,by simp [adjust,e,h2],by simpa [loss,h2] using hz⟩

omit [CharZero K] in
theorem active_test (h : Input x z B) (hq : q.Prime) (hb : 7≤m q B)
    (hr : r.Sample v q g) (i : PairIdx 4) (t : ℕ)
    (hs : r.style v q i.1) :
    Test.t8 q (B.factorization q) ((z^4).factorization q) i g (adjust q t) := by
  have hp : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  have h2 : q≠2 := by intro hh;subst q;linarith only [h.oddB,hb]
  have hh : m q B≠0 := by linarith
  have hb' : B.factorization q≠0 := by unfold m at hh;exact_mod_cast hh
  obtain ⟨E,inst,j,hh'⟩ := hr
  rw [ite_eq_right hh] at hh'
  simp only [Test.t8,h2,hb',ite_false,Test.duo]
  have he : 0≤adjust q t := by simp [adjust,e,h2]
  have hm : (B.factorization q:ℝ)=m q B := rfl
  rw [hm]
  rcases i with ⟨b,i⟩
  cases b
  · obtain ⟨s,ha,hc,hd⟩ := (show r.Axis v (m q B/2) (m q B/2-1) from hs)
    have h₁ := hh'.1 s ha hc
    have e1 : (first.s.contact:ℝ)+(m q B-7)*step.s.contact=m q B/2 := by
      norm_num [first,step];ring
    have e2 : (first.s.deriv:ℝ)+(m q B-7)*step.s.deriv=m q B/2-1 := by
      norm_num [first,step];ring
    apply h₁.charged (a:=first.s) (b:=step.s) (t:=m q B-7) hp Positive.supported_f3
      _ _ _ _ _ he
    · rw [e1];exact hc
    · rw [e2];exact hd j
    · rw [e1];linarith only [hb]
    · rw [e1,e2];linarith
    · norm_num [first,step];linarith only [hb]
  · obtain ⟨s,hx,ha,hc,hd⟩ := (show r.Slope v (m q B/2) (m q B/2-1) from hs)
    have h₁ := hh'.2 s ⟨hx,ha⟩ hc
    have e1 : (first.l.contact:ℝ)+(m q B-7)*step.l.contact=m q B/2 := by
      norm_num [first,step];ring
    have e2 : (first.l.deriv:ℝ)+(m q B-7)*step.l.deriv=m q B/2-1 := by
      norm_num [first,step];ring
    apply h₁.charged (a:=first.l) (b:=step.l) (t:=m q B-7) hp Positive.supported_f3
      _ _ _ _ _ he
    · rw [e1];exact hc
    · rw [e2];exact hd j
    · rw [e1];linarith only [hb]
    · rw [e1,e2];linarith
    · norm_num [first,step];linarith only [hb]

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.zero_test
#print axioms FC.Fibre.Octic.Root.active_test
