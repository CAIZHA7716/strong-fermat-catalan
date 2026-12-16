import ATGMarkSite
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Joint layer images over the valuation ring. Values retain the successive row order. Column permutations preserve the image and determinant valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix Finset

namespace Joint
variable {E : Type} [Field E] {e : ℕ} {v : Val E}

abbrev Sq (e : ℕ) (E : Type) := Matrix (Fin e) (Fin e) E
abbrev V (e : ℕ) (E : Type) := Fin e → E
def whole (v : Val E) (x : V e E) := ∀ i,Ge v (x i) 0
def image (v : Val E) (M : Sq e E) : Set (V e E) := {y | ∃ x,whole v x ∧ M *ᵥ x=y}
def values (v : Val E) (S : Set (V e E)) (i : Fin e) : Set ℝ :=
  {a | ∃ y∈S,(∀ j< i,y j=0) ∧ Eqv v (y i) a}

theorem perm_image (v : Val E) (M : Sq e E) (σ : Equiv.Perm (Fin e)) :
    image v (M.submatrix id σ)=image v M := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x ∘ σ.symm,fun i => hx _,by rw [submatrix_mulVec_equiv,Function.comp_id]⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x ∘ σ,fun i => hx _,by rw [submatrix_mulVec_equiv,Function.comp_id];congr 1;ext;simp⟩

theorem perm_det (v : Val E) (M : Sq e E) (σ : Equiv.Perm (Fin e)) :
    v (M.submatrix id σ).det=v M.det := by
  rw [det_permute']
  rcases Int.units_eq_one_or σ.sign with h|h <;> rw [h] <;> simp

theorem first_pivot (v : Val E) (M : Sq (e+1) E) (hM : M.det≠0) :
    ∃ σ : Equiv.Perm (Fin (e+1)),
      M 0 (σ 0)≠0 ∧ ∀ i,v (M 0 (σ 0))≤v (M 0 (σ i)) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => v (M 0 i)) univ_nonempty
  refine ⟨Equiv.swap 0 i,?_⟩
  rw [Equiv.swap_apply_left]
  refine ⟨?_,fun j => hi _ (mem_univ _)⟩
  intro h
  apply hM
  apply det_eq_zero_of_row_eq_zero 0
  intro j
  by_contra hj
  obtain ⟨x,hx⟩ := Jet.finite v hj
  have hh := hi j (mem_univ _)
  rw [h,v.map_zero,show v (M 0 j)=↑x from hx] at hh
  exact WithTop.not_top_le_coe x hh

end Joint

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Joint.perm_image
#print axioms FC.Fibre.ATG.H.Power.Joint.first_pivot
