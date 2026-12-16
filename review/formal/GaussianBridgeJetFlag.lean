import GaussianBridgeJetRatio

/-! Explicit six-flag dispatch, with no assumption about the splitting
of the weights at a single place. The actual bound is c−1. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Gauss.Jets
open Jet

variable {K : Type} [Field K] {v : Gauss.Val K} {x y z q : ℕ} {ω : K} {m d : ℝ}

theorem cube_cases (f : Frame K x z) (h : ω^3=1) :
    ω=1 ∨ ω=f.ζ ∨ ω=f.ζ^2 := by
  have e : f.ζ^3=1 := by linear_combination (f.ζ-1)*f.hz
  have p : (ω-f.ζ)*(ω-f.ζ^2)=ω^2+ω+1 := by linear_combination -ω*f.hz+e
  have h₀ : (ω-1)*((ω-f.ζ)*(ω-f.ζ^2))=0 := by
    rw [p];linear_combination h
  simpa only [mul_eq_zero,sub_eq_zero] using h₀

theorem negative_cases (f : Frame K x z) (h : ω^3= -1) :
    ω= -1 ∨ ω= -f.ζ ∨ ω= -(f.ζ^2) := by
  have h' : (-ω)^3=1 := by rw [show (-ω)^3= -(ω^3) by ring,h,neg_neg]
  rcases cube_cases f h' with e|e|e
  · exact Or.inl (neg_eq_iff_eq_neg.mp e)
  · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp e))
  · exact Or.inr (Or.inr (neg_eq_iff_eq_neg.mp e))

variable [CharZero K]

theorem short_chart (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (hq : Nat.Prime q) (h2 : q≠2) (h3 : q≠3)
    (hb : ord v (B x z f.ι)=m) (hm : 5≤m) (hd : d≤m/2-1)
    (ht : Touch f v 1 (m/2)) : ShortChart f v (m/2) d := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have hc : 1≤m/2 := by linarith only [hm]
  have δ := short_delta hp he f hv hq h2 hb hm
  obtain ⟨ω,ho,h⟩ := contact_data f hv h3 (Or.inl rfl) hc δ ht
  rcases cube_cases f ho with e|e|e
  · subst ω
    obtain ⟨s,hs,hv'⟩ := y_ratio f hz hc hd h (zero v) (by ring)
    exact ⟨s,Or.inl hs,hv'⟩
  · subst ω
    obtain ⟨s,hs,hv'⟩ := x_ratio f hz hc hd h (neg1 v).ge
      (by linear_combination -(f.ζ-1)*f.hz)
    exact ⟨s,Or.inr (Or.inl hs),hv'⟩
  · subst ω
    obtain ⟨s,hs,hv'⟩ := x_ratio f hz hc hd h (zero v)
      (by linear_combination -(f.ζ^2-f.ζ)*f.hz)
    exact ⟨s,Or.inr (Or.inr hs),hv'⟩

theorem long_chart (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (hq : Nat.Prime q) (h2 : q≠2) (h3 : q≠3)
    (hc : ord v (C x z f.ι)=m) (hm : 5≤m) (hd : d≤m/2-1)
    (ht : Touch f v (-1) (m/2)) : LongChart f v (m/2) d := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have hv2 : Ge v (-2) 0 := by unfold Ge;rw [v.map_neg];exact (odd_two hv h2).ge
  have he' : 1≤m/2 := by linarith only [hm]
  have δ := long_delta hp he f hv hq h2 hc hm
  obtain ⟨ω,ho,h⟩ := contact_data f hv h3 (Or.inr rfl) he' δ ht
  rcases negative_cases f ho with e|e|e
  · subst ω
    obtain ⟨s,hs,hv'⟩ := y_ratio f hz he' hd h hv2 (by linear_combination 2*f.hz)
    exact ⟨s,Or.inl hs,hv'⟩
  · subst ω
    obtain ⟨s,hs,hv'⟩ := x_ratio f hz he' hd h (one v).ge
      (by linear_combination (f.ζ-1)*f.hz)
    exact ⟨s,Or.inr (Or.inl hs),hv'⟩
  · subst ω
    obtain ⟨s,hs,hv'⟩ := x_ratio f hz he' hd h hv2
      (by linear_combination (f.ζ^2-f.ζ+2)*f.hz)
    exact ⟨s,Or.inr (Or.inr hs),hv'⟩

end FC.Fibre.Gauss.Jets
#print axioms FC.Fibre.Gauss.Jets.short_chart
#print axioms FC.Fibre.Gauss.Jets.long_chart
