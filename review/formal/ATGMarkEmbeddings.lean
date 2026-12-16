import ATGMarkGenerator
import Mathlib.NumberTheory.NumberField.Norm

/-! The two quantities in the layer determinant come from an integral basis and a single element generating the different at all primes above q. The product formula is direct, with no comparison of conjugate valuations. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet NumberField Ideal

namespace Discriminant
variable {L : Type} [Field L] [NumberField L] {q e : ℕ}

variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E]

def integral (L : Type) [Field L] [NumberField L] (he : Module.finrank ℚ L=e) :=
  Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis (integralBasis L)).symm.trans he)

def embeddings (L : Type) [Field L] [NumberField L] (E : Type) [Field E] [CharZero E]
    [IsAlgClosed E] (he : Module.finrank ℚ L=e) : Fin e ≃ (L →ₐ[ℚ] E) :=
  (Fintype.equivFinOfCardEq (by rw [AlgHom.card,he])).symm

def basisMatrix (he : Module.finrank ℚ L=e) (σ : Fin e ≃ (L →ₐ[ℚ] E)) :=
  (Algebra.embeddingsMatrixReindex ℚ E ((integralBasis L) ∘ (integral L he).symm) σ).transpose

theorem det_square (he : Module.finrank ℚ L=e) (σ : Fin e ≃ (L →ₐ[ℚ] E)) :
    (basisMatrix he σ).det^2=(discr L:E) := by
  rw [basisMatrix,Matrix.det_transpose,←Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,
    Algebra.discr_reindex,←NumberField.coe_discr,map_intCast]

def parameter (g : LocalGenerator L q) (σ : Fin e ≃ (L →ₐ[ℚ] E)) (i : Fin e) :=
  σ i (g.a:L)

theorem parameter_prod (g : LocalGenerator L q) (σ : Fin e ≃ (L →ₐ[ℚ] E)) :
    ∏ i,parameter g σ i=(Algebra.norm ℤ g.a:E) := by
  have h := σ.prod_comp (fun τ => τ (g.a:L))
  rw [←Algebra.norm_eq_prod_embeddings ℚ E,←Algebra.coe_norm_int,map_intCast] at h
  exact h

omit [IsAlgClosed E] [CharZero E] in
theorem int_val {v : Val E} (hv : Normal v q) {a : ℤ} (ha : a≠0) :
    Eqv v (a:E) (a.natAbs.factorization q) := by
  have hh := hv _ (Int.natAbs_pos.mpr ha)
  have he : (a.natAbs:E)=(a:E) ∨ (a.natAbs:E)= -(a:E) := by
    rcases le_total 0 a with h|h
    · left
      rw [←Int.cast_natCast,Int.natAbs_of_nonneg h]
    right
    rw [←Int.cast_natCast,Int.ofNat_natAbs_of_nonpos h,Int.cast_neg]
  rcases he with h|h
  · rwa [h] at hh
  rwa [h,v.map_neg] at hh

theorem matrix_val (he : Module.finrank ℚ L=e) (σ : Fin e ≃ (L →ₐ[ℚ] E)) {v : Val E}
    (hv : Normal v q) :
    Eqv v (basisMatrix he σ).det ((abs L).factorization q/2:ℝ) := by
  have hh := int_val hv (discr_ne_zero L)
  rw [←det_square he σ] at hh
  have hn := (pow_ne_zero_iff two_ne_zero).mp hh.ne
  obtain ⟨a,ha⟩ := Jet.finite v hn
  have hc := (ha.pow 2).unique hh
  have h : ((abs L).factorization q:ℝ)/2=a := by unfold abs;push_cast at hc;linarith
  rw [h]
  exact ha

theorem parameter_val (hq : q.Prime) (g : LocalGenerator L q) (σ : Fin e ≃ (L →ₐ[ℚ] E))
    {v : Val E} (hv : Normal v q) :
    Eqv v (∏ i,parameter g σ i) (2*((abs L).factorization q/2:ℝ)) := by
  have hn : Algebra.norm ℤ g.a≠0 := (Algebra.norm_ne_zero_iff).mpr g.nz
  rw [parameter_prod,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),←g.norm_order hq]
  exact int_val hv hn

end Discriminant

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Discriminant.matrix_val
#print axioms FC.Fibre.ATG.H.Power.Discriminant.parameter_val
