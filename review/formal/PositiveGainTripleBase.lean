import PositiveGainShiftColumn

/-! A paired reading uses the extra upper output equations at the
same lattice and for the same derivative as the original layers.
The fourth slot is only present when the order profile calls for it. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Positive
open Gain Jet Fibre Fibre.Test

variable {K E : Type} [Field K] [Field E] {ν : Val K} {J : Lift ν E} {y : K}
    {P : Profile} {q : ℕ} {dir : Direction} {w g S : ℝ}

def PairedReading (J : Lift ν E) (y : K) (P : Profile) (q : ℕ)
    (dir : Direction) (w g : ℝ) :=
  ∃ (s : Column P q) (S : ℝ),
    s.original (J.w (J.φ y)) (J.w (J.φ y*J.L y)) ∧ s.uniform ∧
    s.shifted J.w (J.φ y) (J.φ y*J.L y) ∧
    S ≤ Test.cost dir ∧ (s.amount w-S*w)/(mass P:ℝ) ≤ g

theorem PairedReading.basic (h : PairedReading J y P q dir w g) :
    Reading J y P q dir w g := by
  obtain ⟨s,S,ho,hu,_,hf,hg⟩ := h
  rw [J.compatible] at ho
  exact ⟨s,S,ho,hu,hf,hg⟩

theorem Template.rows.paired {raw : ℕ → ℕ → ℝ} {i : ℕ} {t : Template q}
    (h : t.rows P J.w (J.φ y) (J.φ y*J.L y))
    (hT : t.shifted P J.w (J.φ y) (J.φ y*J.L y))
    (hq : Nat.Prime q) (hf : S≤Test.cost dir)
    (hr : raw q i=((t.column P).amount w-S*w)*lg q) :
    PairedReading J y P q dir w (FeeBridge.perUnit P raw q i) :=
  ⟨t.column P,S,h.outputs.original,t.uniform P,hT.column,hf,(perUnit_eq hq hr).ge⟩

def TripleReading (J : Lift ν E) (y : K) (g : ℝ) :=
  PairedReading J y d5 2 .short (3/4) g

theorem Template.rows.triple {raw : ℕ → ℕ → ℝ} {i : ℕ} {t : Template 2}
    (h : t.rows d5 J.w (J.φ y) (J.φ y*J.L y))
    (hT : t.shifted d5 J.w (J.φ y) (J.φ y*J.L y))
    (hr : raw 2 i=((t.column d5).amount (3/4)-Test.cost .short*(3/4))*lg 2) :
    TripleReading J y (FeeBridge.perUnit d5 raw 2 i) :=
  h.paired hT Nat.prime_two le_rfl hr

namespace Dyadic
variable {x δ : ℝ}

theorem two (hd : 1/2≤δ) (hx : 0≤x) :
    min (1+x/2) (9/4-x/2) ≤ pairJ 2 (5/2) δ x := by
  have h₁ := min_le_left (1+x/2) (9/4-x/2)
  have h₂ := min_le_right (1+x/2) (9/4-x/2)
  unfold pairJ
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_)) <;> linarith

theorem first (hx : 3/4≤x) (hx' : x≤15/16) (δ : ℝ) :
    1+x/2+min (1/4) (δ-1/2) ≤ pairJ 2 (5/2) δ x := by
  have h₁ := min_le_left (1/4) (δ-1/2)
  have h₂ := min_le_right (1/4) (δ-1/2)
  unfold pairJ
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_)) <;> linarith

theorem second (hx : 3/4≤x) (δ : ℝ) :
    5/8-x/2+min (1/4) (max 0 (x-δ)) ≤ upper 4 (5/2) δ x/4 := by
  have h₁ := min_le_left (1/4) (max 0 (x-δ))
  have h₂ := min_le_right (1/4) (max 0 (x-δ))
  have h₃ : 0≤eY 4 (δ-x) := by unfold eY; positivity
  rw [upper,le_div_iff₀ (by norm_num : (0:ℝ)<4),le_sub_iff_add_le]
  apply le_min
  · rw [e₂,neg_sub]
    have he : 4*min (1/4) (max 0 (x-δ)) ≤ min 1 (4*max 0 (x-δ)) := by
      apply le_min <;> linarith
    linarith only [he]
  · linarith only [h₁,h₃,hx]

theorem triple (hd : 1/2≤δ) (hx : 3/4≤x) (hx' : x≤15/16) :
    15/8 ≤ pairJ 2 (5/2) δ x + upper 4 (5/2) δ x/4 := by
  have hh : 1/4≤min (1/4) (δ-1/2)+min (1/4) (max 0 (x-δ)) := by
    have ha := le_max_left 0 (x-δ)
    have hb := le_max_right 0 (x-δ)
    rcases min_choice (1/4) (δ-1/2) with h|h <;> rw [h] <;>
      rcases min_choice (1/4) (max 0 (x-δ)) with e|e <;> rw [e] <;> linarith
  linarith only [first hx hx' δ,second hx δ,hh]

end Dyadic
end FC.Positive
#print axioms FC.Positive.PairedReading.basic
#print axioms FC.Positive.Template.rows.triple
#print axioms FC.Positive.Dyadic.triple
