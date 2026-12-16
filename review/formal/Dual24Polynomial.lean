import Dual24Map
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.Splits

/-! All 24 distinct labels exhaust the roots of the expanded
polynomial. Its leading and constant coefficients are both −b. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace FC.Thirteen.Dual
open Polynomial

variable {K : Type} [Field K] {I : Type} [Fintype I]

def poly (b c : K) : K[X] :=
  C (-b)*X^0 + C (32*c-4*b)*X^3 + C (-240*c-4*b)*X^6 +
    C (696*c+4*b)*X^9 + C (-980*c+10*b)*X^12 +
    C (696*c+4*b)*X^15 + C (-240*c-4*b)*X^18 + C (32*c-4*b)*X^21 + C (-b)*X^24

theorem eval_poly (b c U : K) : (poly b c).eval U=c*num (U^3)-b*den (U^3) := by
  rw [(coefficients (U^3)).1,(coefficients (U^3)).2]
  simp only [poly,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

theorem coeff_top (b c : K) : (poly b c).coeff 24= -b := by
  simp only [poly,coeff_add,coeff_C_mul_X_pow]
  norm_num

theorem poly_ne {b : K} (hb : b≠0) (c : K) : poly b c≠0 := by
  intro h
  have hh := coeff_top b c
  rw [h,coeff_zero] at hh
  exact neg_ne_zero.mpr hb hh.symm

theorem poly_degree {b : K} (hb : b≠0) (c : K) : (poly b c).natDegree=24 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ ((coeff_top b c).trans_ne (neg_ne_zero.mpr hb))
  unfold poly
  compute_degree!

theorem poly_lead {b : K} (hb : b≠0) (c : K) : (poly b c).leadingCoeff= -b := by
  rw [leadingCoeff,poly_degree hb,coeff_top]

variable {b c : K} {U : I → K}

theorem poly_roots (hb : b≠0) (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber b c (U i)) :
    (poly b c).roots=(Finset.univ : Finset I).val.map U := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset (Multiset.Nodup.map hU Finset.univ.nodup)]
    intro x hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    rw [mem_roots (poly_ne hb c),IsRoot,eval_poly,sub_eq_zero]
    exact hf i
  · rw [Multiset.card_map,←Finset.card_def,Finset.card_univ,hcard]
    exact (card_roots' _).trans_eq (poly_degree hb c)

theorem poly_factor (hb : b≠0) (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber b c (U i)) :
    poly b c=Polynomial.C (-b)*∏ i,(X-Polynomial.C (U i)) := by
  have he := poly_roots hb hcard hU hf
  have h : (poly b c).roots.card=(poly b c).natDegree := by
    rw [he,Multiset.card_map,←Finset.card_def,Finset.card_univ,hcard,poly_degree hb]
  have hp := C_leadingCoeff_mul_prod_multiset_X_sub_C h
  rw [he,Multiset.map_map,poly_lead hb] at hp
  exact hp.symm

theorem product_one (hb : b≠0) (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber b c (U i)) : ∏ i,U i=1 := by
  have h := congrArg (Polynomial.eval 0) (poly_factor hb hcard hU hf)
  rw [eval_poly,eval_mul,eval_C,eval_prod] at h
  simp only [eval_sub,eval_X,eval_C,zero_sub,Finset.prod_neg,Finset.card_univ,hcard] at h
  norm_num [num,den] at h
  apply mul_left_cancel₀ hb
  rw [mul_one]
  exact h.symm

theorem fiber.map {E : Type} [Field E] {u : K} (h : fiber b c u) (φ : K →+* E) :
    fiber (φ b) (φ c) (φ u) := by
  unfold fiber num den at *
  simpa only [map_mul,map_pow,map_add,map_sub,map_ofNat,map_one] using congrArg φ h

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.poly_factor
#print axioms FC.Thirteen.Dual.product_one
