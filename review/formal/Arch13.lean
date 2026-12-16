import Arch13Sum

/-! Weighted 24-point estimate for large |j|. The input on the finite
part compares the actual adjustment and the actual row minimum.
No binomial Mahler overestimate is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FC.Fibre.Infinity24
open Real Jet
variable {K : Type} [Field K] [CharZero K] {z w : K}
    {t : ℤ} {N : ℕ} {U : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K} {ι : Type*}

theorem weighted13Sharp (hN : 0<N) (hJ : 50000*N≤t.natAbs)
    (pair : Eisen z w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1) :
    (∑ i : Quad, ∑ a∈places, weight a * atEmb (φ a) z w (U i.1 i.2)) ≤
      lg t.natAbs - lg N + 24*(log 6/4 + 0.126335) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=places) (fun a ha =>
    mul_le_mul_of_nonneg_left (Sharp.sum_embedding13 hN hJ pair h (φ a)) (nonneg a ha))).trans
  rw [← Finset.sum_mul,unit,one_mul]

theorem combined13Sharp (hN : 0<N) (hJ : 50000*N≤t.natAbs)
    (pair : Eisen z w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1)
    (row adjust : Quad → ℝ)
    (hfin : (∑ i, adjust i)-(∑ i, row i) ≤ lg N) :
    (∑ i : Quad, ((∑ a∈places, weight a * atEmb (φ a) z w (U i.1 i.2))-row i))+
      (∑ i, adjust i) ≤ (Fintype.card Quad:ℝ)*(lg t.natAbs/24 + log 6/4 + 0.126335) := by
  have h₀ : Fintype.card Quad=24 := by simp [Quad,PairIdx]
  rw [Finset.sum_sub_distrib,h₀,Nat.cast_ofNat]
  linarith only [hfin,weighted13Sharp hN hJ pair h φ places weight nonneg unit]

theorem weighted13 (hN : 0<N) (hJ : 50000*N≤t.natAbs)
    (pair : Eisen z w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1) :
    (∑ i : Quad, ∑ a∈places, weight a * atEmb (φ a) z w (U i.1 i.2)) ≤
      lg t.natAbs - lg N + 24*(log 6/4 + 0.130) := by
  apply (weighted13Sharp hN hJ pair h φ places weight nonneg unit).trans
  linarith

theorem combined13 (hN : 0<N) (hJ : 50000*N≤t.natAbs)
    (pair : Eisen z w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1)
    (row adjust : Quad → ℝ)
    (hfin : (∑ i, adjust i)-(∑ i, row i) ≤ lg N) :
    (∑ i : Quad, ((∑ a∈places, weight a * atEmb (φ a) z w (U i.1 i.2))-row i))+
      (∑ i, adjust i) ≤ (Fintype.card Quad:ℝ)*(lg t.natAbs/24 + log 6/4 + 0.130) := by
  have h₀ : Fintype.card Quad=24 := by simp [Quad,PairIdx]
  rw [Finset.sum_sub_distrib,h₀,Nat.cast_ofNat]
  linarith only [hfin,weighted13 hN hJ pair h φ places weight nonneg unit]

end FC.Fibre.Infinity24
#print axioms FC.Fibre.Infinity24.weighted13
#print axioms FC.Fibre.Infinity24.combined13
#print axioms FC.Fibre.Infinity24.combined13Sharp
