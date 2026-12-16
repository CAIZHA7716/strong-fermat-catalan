import HeightInfinity24
import FeeBridgeTests

/-! Assemble the height fields of the 24-mark comparison. Local
hypotheses use unaveraged row minima, with valuations in units of
log q. The log q factors are restored only by Fibre.total. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.Infinity24
open Real Jet
variable {B N : ℕ}

/-- This finite rearrangement is independent of the cover and its
degree. No hypothesis ties the local permutations at distinct places. -/
theorem aggregate {I : Type} [Fintype I] (p : Places B N)
    (row adjust : I → ℕ → ℕ → ℝ) (bound : ℕ → ℝ)
    (hloc : ∀ q∈p.S, ∀ v∈p.above q, (∑ i, (adjust i q v-row i q v)) ≤ bound q) :
    (∑ i, total p (adjust i))-(∑ i, total p (row i)) ≤
      ∑ q∈p.S, bound q*lg q := by
  unfold total
  rw [Finset.sum_comm (s:=Finset.univ) (t:=p.S),
    Finset.sum_comm (s:=Finset.univ) (t:=p.S),← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_mul,← Finset.sum_mul,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (lg_ge_zero q)
  unfold Fibre.weighted
  rw [Finset.sum_comm (s:=Finset.univ) (t:=p.above q),
    Finset.sum_comm (s:=Finset.univ) (t:=p.above q),← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v∈p.above q, p.weight q v * bound q := by
      apply Finset.sum_le_sum
      intro v hv
      rw [← Finset.mul_sum,← Finset.mul_sum,← mul_sub,← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (hloc q hq v hv) (p.nonneg q hq v hv)
    _ = _ := by rw [← Finset.sum_mul,p.unitMass q hq,one_mul]

theorem finite_sum (p : Places B N) (row adjust : Quad → ℕ → ℕ → ℝ)
    (hloc : ∀ q∈p.S, ∀ v∈p.above q, (∑ i, (adjust i q v-row i q v)) ≤
      (N.factorization q:ℝ)-(if q=2 then 24*Mahler.credit (N.factorization 2) else 0)) :
    (∑ i, total p (adjust i))-(∑ i, total p (row i)) ≤
      lg N-24*Mahler.credit (N.factorization 2)*lg 2 := by
  have h := aggregate p row adjust
    (fun q => (N.factorization q:ℝ)-(if q=2 then 24*Mahler.credit (N.factorization 2) else 0))
    hloc
  simp_rw [sub_mul] at h
  rw [Finset.sum_sub_distrib,log_factor_sum p.right] at h
  apply h.trans_eq
  congr 1
  rw [Finset.sum_eq_single_of_mem 2 p.two]
  · simp
  intro q _ hq
  simp [hq]

variable {K : Type} [Field K] [CharZero K] {z w : K}
    {t : ℤ} {U : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K} {ι : Type*}

theorem heights (hN : 0<N) (h2 : N.factorization 2=0 ∨ 6≤N.factorization 2)
    (pair : Eisen z w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1)
    (p : Places B N) (row adjust : Quad → ℕ → ℕ → ℝ)
    (hloc : ∀ q∈p.S, ∀ v∈p.above q, (∑ i, (adjust i q v-row i q v)) ≤
      (N.factorization q:ℝ)-(if q=2 then 24*Mahler.credit (N.factorization 2) else 0)) :
    (∑ i : Quad, ((∑ a∈places, weight a * atEmb (φ a) z w (U i.1 i.2))-total p (row i)))+
      (∑ i, total p (adjust i)) ≤ (Fintype.card Quad:ℝ)*arch24 t N :=
  combined hN h2 pair h φ places weight nonneg unit
    (fun i => total p (row i)) (fun i => total p (adjust i)) (finite_sum p row adjust hloc)

end FC.Fibre.Infinity24
#print axioms FC.Fibre.Infinity24.aggregate
#print axioms FC.Fibre.Infinity24.finite_sum
#print axioms FC.Fibre.Infinity24.heights
