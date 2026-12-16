import HeightSum12Orbit

/-! All archimedean means are exact for the twelve-point cover. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.Infinity12
open Real Mark Jet Infinity24
variable {K : Type} [Field K] [CharZero K] {z w : K}
    {j : ℚ} {X : PairIdx 6 → K} {U : ℂ} {ι : Type*}

theorem atEmb_exact (C : ℕ) (pair : Eisen z w) (o : Orbit j X) (hf : fiber12 U j)
    (φ : K →+* ℂ) (i : PairIdx 6) :
    atEmb φ z w (X i) = outer12 C U - lg C/12 + log ‖φ (X i)‖/2 := by
  have hv := o.image φ i
  have hn : 0<‖φ (X i)‖ := norm_pos_iff.mpr (root_ne hv)
  have he : ‖φ (X i)‖^2+1=‖φ (X i)‖*(‖φ (X i)‖+‖φ (X i)‖⁻¹) := by
    rw [mul_add,mul_inv_cancel₀ hn.ne',pow_two]
  rw [atEmb,ellipsoid_eq pair,he,log_mul (by positivity) (by positivity),
    log_mul hn.ne' (by positivity),log_sqrt (by norm_num),norm_symm hf hv,outer12]
  ring

theorem sum_embedding (C : ℕ) (pair : Eisen z w) (o : Orbit j X) (hf : fiber12 U j)
    (φ : K →+* ℂ) :
    (∑ i : PairIdx 6, atEmb φ z w (X i)) = 12*outer12 C U-lg C := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin 6, (2*outer12 C U-lg C/6) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [atEmb_exact C pair o hf,atEmb_exact C pair o hf]
      linarith only [o.logs φ i]
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

theorem weighted (C : ℕ) (pair : Eisen z w) (o : Orbit j X) (hf : fiber12 U j)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (unit : ∑ a∈places, weight a=1) :
    (∑ i : PairIdx 6, ∑ a∈places, weight a * atEmb (φ a) z w (X i)) =
      12*outer12 C U-lg C := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,sum_embedding C pair o hf]
  rw [← Finset.sum_mul,unit,one_mul]

end FC.Fibre.Infinity12
#print axioms FC.Fibre.Infinity12.atEmb_exact
#print axioms FC.Fibre.Infinity12.sum_embedding
#print axioms FC.Fibre.Infinity12.weighted
