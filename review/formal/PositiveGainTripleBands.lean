import PositiveGainTripleBase

/-! The breakpoint 5/4 is forced by the slot 4u leaving the profile.
The other breakpoint 5/3 comes from the two branches of the pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Positive.Dyadic
open Gain Jet Set
variable {E : Type} [Field E] {v : Jet.Val E} {Y Z : E} {δ u : ℝ}
    {s : Column d5 (2:ℕ)}

section
variable (h : s.shifted v Y Z) (ho : s.original (v Y) (v Z))
    (hy : Ge v Y (5/2)) (hd : Fixed (v Z) (5/2) δ) (hδ : 1/2≤δ)
include h ho hy hd hδ

theorem three_slots (hu : 1<u) (hv : u<5/4) :
    15/8 ≤ s.value (3/4) u := by
  obtain ⟨h₀,h₁,h₂⟩ := Zero.d52a u hu hv
  have hs : u∈Ico 1 ((2:ℕ):ℝ) := ⟨hu.le,by norm_num;linarith only [hv]⟩
  have hx : 0≤3/4*u := by linarith only [hu]
  have hxc : 3/4*u≤5/2 := by linarith only [hv]
  have ha := h.pair ho (by decide) supported_d5 hs h₀
    (by simpa only [Nat.cast_ofNat] using h₁) hy hd hx hxc
  have hb := h.at_upper (by decide) hs h₀ (by decide : 1≤(2:ℕ)) le_rfl
    (by simpa only [Nat.cast_ofNat] using h₂) hy hd hx hxc
  have ht := triple hδ (by linarith only [hu] : 3/4≤3/4*u) (by linarith only [hv])
  rw [s.value_eq supported_d5 (by norm_num) hs]
  norm_num only [Nat.cast_ofNat,show (2:ℝ)^2=4 by norm_num] at ha hb ⊢
  exact ht.trans (add_le_add ha (div_le_div_of_nonneg_right hb (by norm_num)))

theorem two_slots (hu : 5/4<u) (hv : u<2) :
    min (1+(3/4*u)/2) (9/4-(3/4*u)/2) ≤ s.value (3/4) u := by
  obtain ⟨h₀,h₁,h₂⟩ := Zero.d52b u hu hv
  have hs : u∈Ico 1 ((2:ℕ):ℝ) := ⟨by linarith only [hu],by simpa using hv⟩
  have hx : 0≤3/4*u := by linarith only [hu]
  have hxc : 3/4*u≤5/2 := by linarith only [hv]
  have ha := h.pair ho (by decide) supported_d5 hs h₀
    (by simpa only [Nat.cast_ofNat] using h₁) hy hd hx hxc
  have hz : s.layers u 2 (3/4*u)=0 := by simp only [Column.layers,Nat.cast_ofNat,h₂,
    Finset.range_zero,Finset.sum_empty]
  rw [s.value_eq supported_d5 (by norm_num) hs,hz,zero_div,add_zero]
  exact (two hδ hx).trans ha
end

end FC.Positive.Dyadic
#print axioms FC.Positive.Dyadic.three_slots
#print axioms FC.Positive.Dyadic.two_slots
