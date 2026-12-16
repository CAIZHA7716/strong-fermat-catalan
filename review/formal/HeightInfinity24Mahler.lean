import FourRoots
import GaussianBridgeModel
import CoverIntegral

/-! The unscaled polynomial at the 24-point cover. Each of the four
blocks contributes a binomial of degree six. The six roots have a
common norm even when the block polynomial has a multiple root. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Infinity24
open Polynomial Real Jet

def block {K : Type} [Field K] (w : K) : Polynomial K := X^6-C w
def rawPoly {K : Type} [Field K] (t : ℤ) (N : ℕ) : Polynomial K :=
  C (N:K)*((X^6-1)*(C 9-X^6)^3) - C (64*(t:K))*X^18

variable {K : Type} [Field K] [CharZero K] {ι : Type}
    {t : ℤ} {N : ℕ} {U : Fin 4 → ι → K} {W : Fin 4 → K}

theorem split_poly (hN : 0<N) (h : Split4 (((t:ℚ)/N:ℚ):K) U W) :
    rawPoly t N=C (-(N:K)) * ∏ i, block (W i) := by
  have hn : (N:K)≠0 := by exact_mod_cast hN.ne'
  apply Polynomial.funext
  intro r
  have hs := h.factors (r^6)
  push_cast at hs
  simp only [rawPoly,block,eval_mul,eval_sub,eval_pow,eval_one,eval_C,eval_X,
    Fin.prod_univ_four]
  calc
    _ = (N:K)*((r^6-1)*(9-r^6)^3-64*((t:K)/N)*(r^6)^3) := by field_simp
    _ = _ := by rw [hs];ring

omit [CharZero K] in
theorem map_raw (φ : K →+* ℂ) (t : ℤ) (N : ℕ) :
    (rawPoly (K:=K) t N).map φ=Mahler.coverPoly t N := by
  apply Polynomial.funext
  intro z
  rw [Mahler.eval_poly]
  simp only [rawPoly,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,map_X,
    Polynomial.map_one,map_C,eval_mul,eval_sub,eval_pow,eval_one,eval_C,eval_X]
  simp only [map_natCast,map_mul,map_intCast,map_ofNat]

theorem factored (hN : 0<N) (h : Split4 (((t:ℚ)/N:ℚ):K) U W) (φ : K →+* ℂ) :
    Mahler.coverPoly t N=C (-(N:ℂ)) * ∏ i, block (φ (W i)) := by
  rw [← map_raw φ,split_poly hN h,Polynomial.map_mul,Polynomial.map_prod]
  simp only [block,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
  simp only [map_neg,map_natCast]

theorem block_ne (w : ℂ) : block w≠0 := X_pow_sub_C_ne_zero (by decide) _

theorem root_norm {w u z : ℂ} (hu : u^6=w) (hz : z∈(block w).roots) : ‖z‖=‖u‖ := by
  have he := (mem_roots (block_ne w)).mp hz
  simp only [IsRoot,block,eval_sub,eval_C,eval_pow,eval_X] at he
  have hh := congrArg norm ((sub_eq_zero.mp he).trans hu.symm)
  rw [norm_pow,norm_pow] at hh
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 6≠0)).mp hh

theorem block_measure {w u : ℂ} (hu : u^6=w) :
    (block w).logMahlerMeasure=6*log (max 1 ‖u‖) := by
  have hm : (block w).leadingCoeff=1 := monic_X_pow_sub_C _ (by decide)
  have hcard : (block w).roots.card=6 := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots]
    exact natDegree_X_pow_sub_C _
  have he : (block w).roots.map (fun z => log⁺ ‖z‖) =
      (block w).roots.map (Function.const ℂ (log (max 1 ‖u‖))) := by
    refine Multiset.map_congr rfl ?_
    intro z hz
    simp only [root_norm hu hz,posLog_eq_log_max_one (norm_nonneg _),Function.const_apply]
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,hm,norm_one,log_one,
    zero_add,he,Multiset.map_const,hcard,Multiset.sum_replicate,nsmul_eq_mul]
  norm_num

theorem prod_measure (W : Fin 4 → ℂ) :
    (∏ i, block (W i)).logMahlerMeasure=∑ i, (block (W i)).logMahlerMeasure := by
  rw [Fin.prod_univ_four,Fin.sum_univ_four]
  have h₁ := mul_ne_zero (block_ne (W 0)) (block_ne (W 1))
  have h₂ := mul_ne_zero h₁ (block_ne (W 2))
  rw [logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero h₂ (block_ne (W 3))),
    logMahlerMeasure_mul_eq_add_logMahlerMeasure h₂,
    logMahlerMeasure_mul_eq_add_logMahlerMeasure h₁]

theorem cover_measure (hN : 0<N) (h : Split4 (((t:ℚ)/N:ℚ):K) U W) (φ : K →+* ℂ) :
    (Mahler.coverPoly t N).logMahlerMeasure =
      lg N + ∑ i, (block (φ (W i))).logMahlerMeasure := by
  have hn : -(N:ℂ)≠0 := neg_ne_zero.mpr (by exact_mod_cast hN.ne')
  have hne : (∏ i, block (φ (W i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => block_ne _
  rw [factored hN h φ,logMahlerMeasure_C_mul hn hne,prod_measure (fun i => φ (W i)),
    norm_neg,Complex.norm_natCast]
  rfl

end FC.Fibre.Infinity24
#print axioms FC.Fibre.Infinity24.factored
#print axioms FC.Fibre.Infinity24.block_measure
#print axioms FC.Fibre.Infinity24.cover_measure
