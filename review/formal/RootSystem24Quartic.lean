import Orient24
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The quartic determining the four six-element blocks. Its analytic
branch parameters are 0 and 1, excluded by primitivity of the triple. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Project24.Roots
open Polynomial
variable {K : Type} [Field K] {J : K} {W : Fin 4 → K}

def quartic (J : K) : Polynomial K :=
  (X-C 1)*(X-C 9)^3+C (64*J)*X^3

theorem quartic_eval (J T : K) :
    eval T (quartic J)=(T-1)*(T-9)^3+64*J*T^3 := by
  simp only [quartic,eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_C]

theorem shape (J : K) : (quartic J).natDegree=4 ∧ (quartic J).Monic := by
  have hm := (monic_X_sub_C (1:K)).mul ((monic_X_sub_C (9:K)).pow 3)
  have hd : ((X-C (1:K))*(X-C 9)^3).natDegree=4 := by
    rw [natDegree_mul (monic_X_sub_C _).ne_zero ((monic_X_sub_C _).pow 3).ne_zero,
      natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C]
  have hl : (C (64*J)*X^3).natDegree < ((X-C (1:K))*(X-C 9)^3).natDegree :=
    (natDegree_C_mul_X_pow_le _ _).trans_lt (by rw [hd];decide)
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt hl).trans hd,hm.add_of_left (degree_lt_degree hl)⟩

def Factors (J : K) (W : Fin 4 → K) :=
  ∀ T, (T-1)*(9-T)^3-64*J*T^3= -(T-W 0)*(T-W 1)*(T-W 2)*(T-W 3)

theorem choose_four (J : ℂ) : ∃ W : Fin 4 → ℂ, Factors J W := by
  have hs := IsAlgClosed.splits (quartic J)
  obtain ⟨a,b,c,d,h⟩ :=
    Multiset.card_eq_four.mp (hs.natDegree_eq_card_roots.symm.trans (shape J).1)
  refine ⟨![a,b,c,d],?_⟩
  intro T
  have hv := hs.eval_eq_prod_roots T
  rw [quartic_eval,h,(shape J).2.leadingCoeff] at hv
  simp at hv ⊢
  linear_combination -hv

theorem Factors.fibre (h : Factors J W) (i : Fin 4) : Poles.fibre (W i) J := by
  apply sub_eq_zero.mp
  rw [h]
  fin_cases i <;> simp

variable [CharZero K]

theorem Factors.ne_zero (h : Factors J W) (i : Fin 4) : W i≠0 := by
  intro he
  have hf := h.fibre i
  norm_num [Poles.fibre,he] at hf

theorem Factors.identity (h : Factors J W) : quartic J=∏ i, (X-C (W i)) := by
  apply Polynomial.funext
  intro T
  rw [quartic_eval,Fin.prod_univ_four]
  simp only [eval_mul,eval_sub,eval_C,eval_X]
  linear_combination -(h T)

omit [CharZero K] in
theorem derivative_identity (J T : K) :
    T*eval T (derivative (quartic J))-3*eval T (quartic J)=
      (T-9)^2*(T^2+18*T-27) := by
  simp [quartic,derivative_mul,derivative_pow]
  ring

theorem simple (h₀ : J≠0) (h₁ : J≠1) (h : Factors J W) (i : Fin 4) :
    eval (W i) (derivative (quartic J))≠0 := by
  have hf := h.fibre i
  unfold Poles.fibre at hf
  have hn := h.ne_zero i
  have he : eval (W i) (quartic J)=0 := by
    rw [quartic_eval]
    linear_combination -hf
  intro hd
  have hd' := derivative_identity J (W i)
  rw [hd,he,mul_zero,mul_zero,sub_zero,eq_comm,mul_eq_zero] at hd'
  rcases hd' with h₉|h₂
  · have h₉' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₉)
    rw [h₉'] at hf
    exact h₀ (by linear_combination -hf/46656)
  · have hz : (J-1)*(64*(W i)^3)=0 := by
      linear_combination -hf - ((W i)^2+18*W i-27)*h₂
    exact (mul_ne_zero (sub_ne_zero.mpr h₁)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))) hz

theorem distinct (h₀ : J≠0) (h₁ : J≠1) (h : Factors J W) : Function.Injective W := by
  intro i j hij
  by_contra hne
  apply simple h₀ h₁ h i
  rw [h.identity,derivative_prod_finset,eval_finsetSum]
  apply Finset.sum_eq_zero
  intro k _
  rw [eval_mul,eval_prod]
  apply mul_eq_zero_of_left
  by_cases hk : i=k
  · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨by exact hk ▸ Ne.symm hne,Finset.mem_univ j⟩)
    simp [hij]
  · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ i⟩)
    simp

end FC.Fibre.Project24.Roots
#print axioms FC.Fibre.Project24.Roots.choose_four
#print axioms FC.Fibre.Project24.Roots.distinct
