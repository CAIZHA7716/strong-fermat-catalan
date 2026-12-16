import PositiveGainJet

/-! The elementary valuation argument behind the isolated estimate.
No assumptions about relative sizes of the actual contact or derivative,
and neither needs to be nonzero. The period ring is only used outside
this file, to realize the indicated output equations. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Positive
open Gain Jet

variable {E : Type} [Field E] {v : Jet.Val E}
    {U V W Y Z A R α β : E} {r x a b : ℝ} {n : ℕ}

def Span (v : Jet.Val E) (U V A : E) :=
  ∃ α β : E, Ge v α 0 ∧ Ge v β 0 ∧ A=U*α+V*β

/-- U is the positive shift, V the constant term of the other
coordinate, W its first derivative term. For the second reading
the preceding constant term has to vanish. -/
def Outputs (v : Jet.Val E) (Y Z : E) (n : ℕ) (x a b : ℝ) : Prop :=
  ∃ U V W : E, Eqv v U (x/2) ∧ U*V=Y ∧ U*W=Z ∧
    (∃ A, Span v U V A ∧ Eqv v A a) ∧
    (n=2 → ∃ α β R : E, Ge v α 0 ∧ Ge v β 0 ∧ U*α+V*β=0 ∧
      Span v U V R ∧ Eqv v (R+W*β) b)

theorem Span.ge (h : Span v U V A) (hU : Ge v U r) (hV : Ge v V r) :
    Ge v A r := by
  obtain ⟨α,β,ha,hb,rfl⟩ := h
  simpa only [add_zero] using (hU.mul ha).add (hV.mul hb)

theorem remove (hU : Eqv v U r) (V : E) :
    v (U*V)+↑(-r)=v V := by
  rw [v.map_mul,show v U=↑r from hU,add_comm _ (v V),add_assoc,
    ← WithTop.coe_add,add_neg_cancel,WithTop.coe_zero,add_zero]

theorem product_ge (h : Ge v β 0) (Z : E) : v Z ≤ v (Z*β) := by
  rw [v.map_mul]
  apply le_add_of_nonneg_right
  simpa only [Ge,WithTop.coe_zero] using h

theorem second_output (hr : (r:WithTop ℝ)=min (v U) (v V))
    (hW : U*W=Z) (ha : Ge v α 0) (hb : Ge v β 0) (hz : U*α+V*β=0) :
    v Z + ↑(-r) ≤ v (W*β) := by
  rcases min_choice (v U) (v V) with h|h
  · have h₀ : Eqv v U r := (hr.trans h).symm
    have hi : v Z ≤ v (U*(W*β)) := by
      rw [← mul_assoc,hW]
      exact product_ge hb _
    exact (add_le_add_left hi _).trans_eq (remove h₀ _)
  · have h₀ : Eqv v V r := (hr.trans h).symm
    have he : V*(W*β)= -(Z*α) := by
      rw [← hW]
      linear_combination W * hz
    have hi : v Z ≤ v (V*(W*β)) := by
      rw [he,v.map_neg]
      exact product_ge ha _
    exact (add_le_add_left hi _).trans_eq (remove h₀ _)

theorem Outputs.actual (h : Outputs v Y Z n x a b) : Actual n (v Y) (v Z) x a b := by
  obtain ⟨U,V,W,hU,hV,hW,⟨A,hA,ha⟩,h₂⟩ := h
  have hfin : min (v U) (v V) ≠ ⊤ := by
    intro he
    have ht := min_le_left (v U) (v V)
    rw [he,show v U=↑(x/2) from hU] at ht
    exact WithTop.coe_ne_top (top_unique ht)
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hu : Ge v U r := hr.le.trans (min_le_left _ _)
  have hv : Ge v V r := hr.le.trans (min_le_right _ _)
  refine ⟨r,?_,?_,fun he => ?_⟩
  · rw [← hV,remove hU,← show v U=↑(x/2) from hU]
    exact hr
  · exact WithTop.coe_le_coe.mp ((hA.ge hu hv).trans_eq ha)
  · obtain ⟨α,β,R,hα,hβ,hz,hR,hb⟩ := h₂ he
    exact (min_le_min (show (r:WithTop ℝ) ≤ v R from hR.ge hu hv)
      (second_output hr hW hα hβ hz)).trans ((v.map_add _ _).trans_eq hb)

variable {P : Profile} {p : ℝ} {s : Column P p}

def Column.outputs (s : Column P p) (v : Jet.Val E) (Y Z : E) : Prop :=
  ∀ u∈Set.Ico 1 p, ∀ k≤2, 0<Zero.orderAt P (p^k*u) →
    ∀ x : ℚ, 0≤x → Outputs v Y Z (Zero.orderAt P (p^k*u)) (p^k*x)
      (s.read u k 0 x) (s.read u k 1 x)

theorem Column.outputs.original (h : s.outputs v Y Z) : s.original (v Y) (v Z) :=
  fun u hu k hk hn x hx => (h u hu k hk hn x hx).actual

variable {K : Type} [Field K] {ν : Jet.Val K} {j : Jet.Lift ν E} {y : K}

theorem Column.outputs.jet (h : s.outputs j.w (j.φ y) (j.φ y*j.L y)) :
    s.original (ν y) (j.w (j.φ y*j.L y)) := by
  rw [← j.compatible y]
  exact h.original

end FC.Positive
#print axioms FC.Positive.Outputs.actual
#print axioms FC.Positive.Column.outputs.jet
