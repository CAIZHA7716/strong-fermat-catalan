import OcticJetMenus

/-! Euclidean primitive lines. The projective chart is integral at its
chosen place and the first basis vector is primitive at every place.
The unrestricted charge is zero on axes and log(2)/2 on slopes. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.Octic
open Jet Infinity24

def lineHeight (α : ℤ × ℤ) := Real.log ((α.1:ℝ)^2+(α.2:ℝ)^2)/2

def Coordinates {K : Type} [Field K] (A B y : K) (S : ℝ) :=
  ∃ α β : ℤ × ℤ,
    (α.1*β.2-α.2*β.1=1 ∨ α.1*β.2-α.2*β.1= -1) ∧
    (∃ t : K, t≠0 ∧ A=t*(α.1+y*β.1) ∧ B=t*(α.2+y*β.2)) ∧
    (∀ (v : Val K) (q : ℕ), Normal v q → min (v (α.1:K)) (v (α.2:K))=0) ∧
    (∀ P, max (lineHeight α) (-Choice.massB P/2)=S)

theorem line_eq {α : ℤ × ℤ} {S : ℝ} (h : lineHeight α=S) (hs : 0≤S) (P : Gain.Profile) :
    max (lineHeight α) (-Choice.massB P/2)=S := by
  rw [h,max_eq_left]
  linarith only [hs,Choice.massB_nonneg P]

namespace Root
variable {K : Type} [Field K] {B z q : ℕ} {r : Root K B z}
  {v : Val K} {y : K} {support : Prop} {a : Index K}

theorem axis_basis (h : r.AxisRow y) : Coordinates r.X r.Y y 0 := by
  rcases h with ⟨hx,h⟩|⟨hy,h⟩
  · refine ⟨(1,0),(0,1),Or.inl (by norm_num),⟨r.X,hx,by simp,?_⟩,
      fun _ _ hv => alpha_min hv false 0,line_eq (by norm_num [lineHeight]) le_rfl⟩
    simpa only [Int.cast_zero,Int.cast_one,zero_add,mul_one] using h.symm.trans (mul_comm y r.X)
  · refine ⟨(0,1),(1,0),Or.inr (by norm_num),⟨r.Y,hy,?_,by simp⟩,
      fun _ _ hv => alpha_min hv true 0,line_eq (by norm_num [lineHeight]) le_rfl⟩
    simpa only [Int.cast_zero,Int.cast_one,zero_add,mul_one] using h.symm.trans (mul_comm y r.Y)

theorem slope_basis (h : r.SlopeRow y) : Coordinates r.X r.Y y (Test.cost .slope) := by
  have hh : 0≤Test.cost .slope := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  rcases h with ⟨hx,h|h⟩
  · refine ⟨(1,1),(0,-1),Or.inr (by norm_num),⟨r.X,hx,by simp,?_⟩,
      fun _ _ hv => alpha_min hv false 1,line_eq (by norm_num [lineHeight,Test.cost]) hh⟩
    norm_num
    linear_combination h
  · refine ⟨(1,-1),(0,1),Or.inl (by norm_num),⟨r.X,hx,by simp,?_⟩,
      fun _ _ hv => alpha_min hv false (-1),line_eq (by norm_num [lineHeight,Test.cost]) hh⟩
    norm_num
    linear_combination -h

theorem Legal.basis (ha : r.Legal v q support a) :
    Coordinates r.X r.Y (chart a) (fee a) := by
  rcases a with y|⟨l,y⟩
  · exact axis_basis ha.1
  cases l
  · exact axis_basis ha.2.2.1
  · exact slope_basis ha.2.2.1

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.Legal.basis
