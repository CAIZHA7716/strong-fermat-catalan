import PositiveGainSlots

/-! Rational shifts and isolated pivot bounds. The first pivot r
belongs to the isolated slot. The restriction to the common kernel
only increases each layer's minimum valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Positive
open Gain Real Set MeasureTheory Filter Topology
variable {P : Profile} {c d x a b r : ℝ} {n : ℕ}

theorem layers_le_two (hs : Sorted P) (z : ℝ) : Zero.orderAt P z≤2 := by
  induction P with
  | nil => simp [Zero.orderAt]
  | cons I P ih =>
    have h := List.pairwise_cons.mp hs
    have he : Zero.orderAt (I::P) z =
        (if (I.1:ℝ)≤z ∧ z<I.2.1 then (if I.2.2 then 2 else 1) else 0)+Zero.orderAt P z := by
      simp only [Zero.orderAt,List.map_cons,List.sum_cons]
    rw [he]
    split
    · next hz =>
      have ht : Zero.orderAt P z=0 := by
        apply absent
        intro J hj hh
        exact hz.2.not_ge ((h.1 J hj).trans hh.1)
      rw [ht]
      split <;> decide
    · simpa only [zero_add] using ih h.2

def first (c x : ℝ) := min (x/2) (c-x/2)

def Lower (n : ℕ) (c d x a b : ℝ) : Prop :=
  ∃ r : ℝ, first c x ≤ r ∧ r≤a ∧ (n=2 → min r (d-r) ≤ b)

/-- A formulation in terms of the actual contact and derivative
valuations. Either valuation may be infinite. -/
def Actual (n : ℕ) (C D : WithTop ℝ) (x a b : ℝ) : Prop :=
  ∃ r : ℝ, (r:WithTop ℝ) = min (↑(x/2)) (C+↑(-(x/2))) ∧ r≤a ∧
    (n=2 → min (↑r) (D+↑(-r)) ≤ (b:WithTop ℝ))

theorem Actual.lower {C D : WithTop ℝ} (h : Actual n C D x a b)
    (hc : ↑c≤C) (hd : ↑d≤D) : Lower n c d x a b := by
  obtain ⟨r,hr,ha,hb⟩ := h
  refine ⟨r,?_,ha,fun he => ?_⟩
  · apply WithTop.coe_le_coe.mp
    rw [hr,first,WithTop.coe_min,sub_eq_add_neg,WithTop.coe_add]
    exact min_le_min le_rfl (add_le_add_left hc _)
  · apply WithTop.coe_le_coe.mp
    rw [WithTop.coe_min,sub_eq_add_neg,WithTop.coe_add]
    exact le_trans (min_le_min le_rfl (add_le_add_left hd _)) (hb he)

theorem Lower.weaken {C D : ℝ} (h : Lower n C D x a b)
    (hc : c≤C) (hd : d≤D) : Lower n c d x a b := by
  obtain ⟨r,hr,ha,hb⟩ := h
  exact ⟨r,(min_le_min le_rfl (sub_le_sub_right hc _)).trans hr,ha,
    fun h₂ => (min_le_min le_rfl (sub_le_sub_right hd _)).trans (hb h₂)⟩

theorem one_pivot (h : Lower 1 c d x a b) : branch 1 c d x ≤ a := by
  obtain ⟨r,hr,ha,_⟩ := h
  exact hr.trans ha

theorem two_pivots (h : Lower 2 c d x a b) : branch 2 c d x ≤ a+b := by
  obtain ⟨r,hr,ha,hb⟩ := h
  unfold first at hr
  have hs : min x (min d (2*c-x)) ≤ 2*r := by
    rcases min_le_iff.mp hr with he|he
    · exact (min_le_left _ _).trans (by linarith)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  have hd : min x (min d (2*c-x)) ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  change min x (min d (2*c-x)) ≤ a+b
  rcases min_le_iff.mp (hb rfl) with h₀|h₀ <;> linarith

def mesh (x : ℝ) (n : ℕ) : ℚ := (⌊x*n⌋₊:ℚ)/n

theorem extend (hx : 0≤x) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t : ℚ, 0≤t → f t≤g t) : f x≤g x := by
  have ht : Tendsto (fun n => (mesh x n:ℝ)) atTop (𝓝 x) := by
    simpa only [mesh,Rat.cast_div,Rat.cast_natCast,Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop hx).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply le_of_tendsto_of_tendsto' ((hf.tendsto x).comp ht) ((hg.tendsto x).comp ht)
  intro n
  exact h (mesh x n) (by unfold mesh; positivity)

theorem continuous_branch (n : ℕ) (c d q : ℝ) :
    Continuous (fun x => branch n c d (q*x)) := by
  unfold branch
  split_ifs <;> fun_prop

end FC.Positive
#print axioms FC.Positive.Actual.lower
#print axioms FC.Positive.two_pivots
#print axioms FC.Positive.extend
