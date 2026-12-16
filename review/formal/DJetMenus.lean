import DJets
import XJetChoiceBase

/-! Each D choice uses one genuine column. The short dyadic request
at order three needs the two shifted upper outputs of this very
column. No extra estimate is required at any other charged weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.D
open Jet Gain Spectral

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
  {A B C q : ℕ} {r g : ℝ} {a : Choice.Index K} {y : K}

def menu (B C q : ℕ) : Choice.Menu :=
  fun l t => (5≤(side B C l).factorization q ∧ t=weight q (Six.m q (side B C l)) l) ∨
    (q=2 ∧ l=false ∧ B.factorization 2=3 ∧ t=3/4)

def free (C q : ℕ) := q=2 ∧ C.factorization 2=3

theorem finite_menu (B C q : ℕ) : Choice.FiniteMenu (menu B C q) := by
  intro l
  apply ((Set.finite_singleton (weight q (Six.m q (side B C l)) l)).union
    (Set.finite_singleton (3/4))).subset
  intro t ht
  rcases ht with h|h
  · exact .inl h.2
  · exact .inr h.2.2.2

def triple (a : Choice.Index K) := ∃ y, a=.inr (.inr (false,y,3/4))

def Computed (j : Lift v E) (q : ℕ) (a : Choice.Index K) (raw : ℝ) :=
  let y := Choice.chart a
  ∃ s : Positive.Column d5 q,
    s.original (v y) (j.w (j.φ y*j.L y)) ∧ s.uniform ∧
    (Choice.neutral a → s.controls (v y) (j.w (j.φ y*j.L y))) ∧
    (q=2 → triple a → s.shifted j.w (j.φ y) (j.φ y*j.L y)) ∧
    raw=Choice.amount a s

theorem Computed.basic (h : Computed j q a r) : Choice.Computed j d5 q a r := by
  obtain ⟨s,ho,hu,hz,_,hr⟩ := h
  exact ⟨s,ho,hu,hz,hr⟩

theorem Computed.special (h : Computed j 2 (.inr (.inr (false,y,3/4))) r) (hle : r≤g) :
    Positive.TripleReading j y (Choice.normed d5 2 g) := by
  obtain ⟨s,ho,hu,_,ht,hr⟩ := h
  have hlg : 0<lg 2 := Real.log_pos (by norm_num)
  have ha := div_le_div_of_nonneg_right hle (mul_pos Positive.supported_d5.mass_pos hlg).le
  rw [hr,Choice.amount,mul_div_mul_right _ _ hlg.ne'] at ha
  refine ⟨s,Test.cost .short,?_,hu,ht rfl ⟨y,rfl⟩,le_rfl,ha⟩
  rw [j.compatible]
  exact ho

theorem of_template {t : Positive.Template q} {z w x : K} {M : Choice.Menu} {extra : Prop}
    (hq : q.Prime) (ha : Choice.Legal v z w x M extra a)
    (h : t.rows d5 j.w (j.φ (Choice.chart a)) (j.φ (Choice.chart a)*j.L (Choice.chart a)))
    (hT : Choice.neutral a → q<5 →
      t.upper d5 j.w (j.φ (Choice.chart a)) (j.φ (Choice.chart a)*j.L (Choice.chart a)))
    (hU : q=2 → triple a →
      t.shifted d5 j.w (j.φ (Choice.chart a)) (j.φ (Choice.chart a)*j.L (Choice.chart a)))
    (hr : r=Choice.amount a (t.column d5)) : Computed j q a r := by
  refine ⟨t.column d5,h.outputs.jet,t.uniform d5,?_,fun hq ht => (hU hq ht).column,hr⟩
  intro hn
  apply Positive.Column.pairOutputs.jet _ hq (Choice.integral ha).1
  by_cases h5 : 5≤q
  · exact (t.column d5).large _ _ _ Positive.supported_d5 h5
  exact (hT hn (by omega)).pairs

end FC.Fibre.D
#print axioms FC.Fibre.D.Computed.special
#print axioms FC.Fibre.D.of_template
