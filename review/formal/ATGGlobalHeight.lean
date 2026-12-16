import ATGFrame
import NumberFieldFiniteHeight

/-! The homogeneous point height in H, expressed via Mathlib's
product-formula absolute values on all finite places. A primitive
integral flag has no finite contribution. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral NumberField Matrix

def matrix : Metric → Matrix.SpecialLinearGroup (Fin 2) ℝ
  | .hex => Infinity24.L
  | .euclid => 1

def applied (g : Metric) (X Y : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (![X,Y] ᵥ* (matrix g).val.map Complex.ofReal)

theorem norm_eq (g : Metric) (X Y : ℂ) :
    Real.log ‖applied g X Y‖=metricLog g X Y := by
  cases g
  · rfl
  have h₀ : applied .euclid X Y 0=X := by
    simp [applied,matrix]
  have h₁ : applied .euclid X Y 1=Y := by
    simp [applied,matrix]
  have he : ‖applied .euclid X Y‖^2=‖X‖^2+‖Y‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,h₀,h₁]
  rw [metricLog,←he,Real.log_pow]
  norm_num

variable {K : Type} [Field K] [NumberField K]

def projective (g : Metric) (X Y : K) :=
  ((∑ φ : K →+* ℂ, Real.log ‖applied g (φ X) (φ Y)‖) +
    (∑' v : FinitePlace K, Real.log (max (v X) (v Y))))/(Module.finrank ℚ K:ℝ)

theorem projective_eq (g : Metric) (X Y : K) :
    projective g X Y=height g X Y := by
  have he : Tail.sumAll (Finite.finitePlaces K 1 1 1)
      (fun q l => (min (Finite.val K q l X) (Finite.val K q l Y)).untop₀) =
      -(∑' v : FinitePlace K, Real.log (max (v X) (v Y)))/(Module.finrank ℚ K:ℝ) :=
    Finite.sumAll_eq K 1 1 1 (fun v => (min (v X) (v Y)).untop₀)
      (fun v => Real.log (max (v X) (v Y)))
      (summable_of_hasFiniteSupport (Finite.pair_finite K X Y))
      (fun q P => Finite.log_pair K q P X Y)
  rw [projective,height,he,neg_div,sub_neg_eq_add,add_div]
  simp_rw [norm_eq]

theorem flag_height (g : Metric) (a : ℤ × ℤ)
    (ha : ∀ (v : Val K) (q : ℕ), Jet.Normal v q → min (v (a.1:K)) (v (a.2:K))=0) :
    projective g (a.1:K) (a.2:K)=line g a := by
  have h₀ : Tail.sumAll (Finite.finitePlaces K 1 1 1)
      (fun q l => (min (Finite.val K q l (a.1:K)) (Finite.val K q l (a.2:K))).untop₀)=0 := by
    unfold Tail.sumAll
    refine Eq.trans (tsum_congr ?_) (tsum_zero (β:=ℕ) (α:=ℝ))
    intro q
    split
    · next hq =>
      rw [weighted,Finset.sum_eq_zero,zero_mul]
      intro l _
      rw [ha _ _ (Finite.normalized K hq l),WithTop.untop₀_zero,mul_zero]
    · rfl
  rw [projective_eq,height,h₀,sub_zero]
  simp only [map_intCast,Finset.sum_const,Finset.card_univ,NumberField.Embeddings.card,
    nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne')

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.norm_eq
#print axioms FC.Fibre.ATG.H.projective_eq
#print axioms FC.Fibre.ATG.H.flag_height
