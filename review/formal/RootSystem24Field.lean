import RootSystem24Labels
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.NumberTheory.NumberField.Basic

/-! A single finite Galois subfield of the complex numbers for the
Eisenstein coefficient and every block of the 24-point cover. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Project24.Roots
open Polynomial

def polynomial (j : ℚ) : Polynomial ℚ :=
  (X^2+X+1)*((X^6-1)*(X^6-9)^3+C (64*j)*X^18)

theorem polynomial_ne (j : ℚ) : polynomial j≠0 := by
  intro hh
  have he := congrArg (eval (0:ℚ)) hh
  norm_num [polynomial] at he

theorem eval_poly (j : ℚ) (x : ℂ) :
    aeval x (polynomial j)=(x^2+x+1)*((x^6-1)*(x^6-9)^3+64*j*(x^6)^3) := by
  simp only [polynomial,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,aeval_X,aeval_C]
  rw [show (algebraMap ℚ ℂ) j=(j:ℂ) by simp]
  ring

def extension (j : ℚ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((polynomial j).rootSet ℂ)

instance splits (j : ℚ) : IsSplittingField ℚ (extension j) (polynomial j) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance fd (j : ℚ) : FiniteDimensional ℚ (extension j) :=
  IsSplittingField.finiteDimensional _ (polynomial j)

instance numberField (j : ℚ) : NumberField (extension j) :=
  NumberField.mk

instance galois (j : ℚ) : IsGalois ℚ (extension j) := by
  let _ : Normal ℚ (extension j) := Normal.of_isSplittingField (polynomial j)
  exact IsGalois.mk

theorem member (j : ℚ) {x : ℂ} (h : x^2+x+1=0 ∨ Poles.fibre (x^6) (j:ℂ)) :
    x∈extension j := by
  apply IntermediateField.subset_adjoin ℚ ((polynomial j).rootSet ℂ)
  refine mem_rootSet.mpr ⟨polynomial_ne j,?_⟩
  rw [eval_poly,mul_eq_zero]
  rcases h with h|h
  · exact Or.inl h
  · right
    unfold Poles.fibre at h
    linear_combination -h

theorem exists_zeta : ∃ z : ℂ, z^2+z+1=0 := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (by decide : 0<2)
  exact ⟨(d-1)/2,by linear_combination hd/4⟩

theorem exists_table (j : ℚ) : Nonempty (Table (extension j) j) := by
  obtain ⟨z,hz⟩ := exists_zeta
  obtain ⟨W,hW⟩ := choose_four (j:ℂ)
  choose U hU using (fun i => IsAlgClosed.exists_pow_nat_eq (W i) (by decide : 0<6))
  have hmem (i : Fin 4) : U i ∈ extension j := by
    apply member
    right
    rw [hU]
    exact hW.fibre i
  let a : extension j := ⟨z,member j (Or.inl hz)⟩
  let f (i : Fin 4) : extension j := ⟨U i,hmem i⟩
  let φ : extension j →+* ℂ := (extension j).val.toRingHom
  have he : φ a=z := rfl
  have hh (i) : φ (f i)=U i := rfl
  refine ⟨⟨a,?_,f,?_⟩⟩
  · apply φ.injective
    simpa only [map_pow,map_add,map_zero,map_one,he] using hz
  · intro T
    apply φ.injective
    simp only [map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_ratCast,hh,hU]
    exact hW (φ T)

def table (j : ℚ) : Table (extension j) j := Classical.choice (exists_table j)

end FC.Fibre.Project24.Roots
#print axioms FC.Fibre.Project24.Roots.numberField
#print axioms FC.Fibre.Project24.Roots.galois
#print axioms FC.Fibre.Project24.Roots.exists_table
