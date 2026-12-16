import HeightInfinity24Metric

/-! Weighted archimedean contribution to the 24-point height sum.
The factor 64 is handled only after using the raw polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FC.Fibre.Infinity24
open Real Jet
variable {K : Type} [Field K] [CharZero K] {z w : K}
    {t : ℤ} {N : ℕ} {U : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K} {ι : Type*}

theorem weighted (hN : 0<N) (pair : Eisen z w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1) :
    (∑ i : Quad, ∑ a∈places, weight a * atEmb (φ a) z w (U i.1 i.2)) ≤
      (Mahler.coverPoly t N).logMahlerMeasure-lg N+24*(log 2/2+log 3/4) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=places) (fun a ha =>
    mul_le_mul_of_nonneg_left (sum_embedding hN pair h (φ a)) (nonneg a ha))).trans
  rw [← Finset.sum_mul,unit,one_mul]

theorem normalized (hN : 0<N) (h2 : N.factorization 2=0 ∨ 6≤N.factorization 2)
    (pair : Eisen z w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1) :
    (∑ i : Quad, ∑ a∈places, weight a * atEmb (φ a) z w (U i.1 i.2)) +
        lg N - 24*Mahler.credit (N.factorization 2)*lg 2 ≤ 24*arch24 t N := by
  have hw := weighted hN pair h φ places weight nonneg unit
  have hs := Mahler.log_scaling t hN h2
  rw [arch24,show lg 2=log 2 by norm_num [lg]]
  linarith only [hw,hs]

/-- The finite row sum and the corrections are separate inputs.
No sign or normalization change is left to the caller. -/
theorem combined (hN : 0<N) (h2 : N.factorization 2=0 ∨ 6≤N.factorization 2)
    (pair : Eisen z w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1)
    (row adjust : Quad → ℝ)
    (hfin : (∑ i, adjust i)-(∑ i, row i) ≤
      lg N - 24*Mahler.credit (N.factorization 2)*lg 2) :
    (∑ i : Quad, ((∑ a∈places, weight a * atEmb (φ a) z w (U i.1 i.2))-row i))+
      (∑ i, adjust i) ≤ (Fintype.card Quad:ℝ)*arch24 t N := by
  have h₀ : Fintype.card Quad=24 := by simp [Quad,PairIdx]
  rw [Finset.sum_sub_distrib,h₀,Nat.cast_ofNat]
  linarith only [hfin,normalized hN h2 pair h φ places weight nonneg unit]

end FC.Fibre.Infinity24
#print axioms FC.Fibre.Infinity24.weighted
#print axioms FC.Fibre.Infinity24.normalized
#print axioms FC.Fibre.Infinity24.combined
