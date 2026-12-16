import HeightSum24

/-! Construct the 24-mark comparison directly from the finite-place
ledger, actual raw comparisons and the local reading tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Fibre.Infinity24
open Real Jet
variable {B N : ℕ} {K : Type} [Field K] [CharZero K] {z w : K}
    {t : ℤ} {U : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K} {ι : Type*}

section
variable (hN : 0<N) (h2 : N.factorization 2=0 ∨ 6≤N.factorization 2)
    (pair : Eisen z w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1)
    (p : Places B N) (row adjust : Quad → ℕ → ℕ → ℝ)
    (hloc : ∀ q∈p.S, ∀ v∈p.above q, (∑ i, (adjust i q v-row i q v)) ≤
      (N.factorization q:ℝ)-(if q=2 then 24*Mahler.credit (N.factorization 2) else 0))
    (raw : Quad → ℕ → ℕ → ℝ)
    (spectral : ∀ i : Quad, FeeBridge.RawAt p Gain.f (raw i)
      ((∑ a∈places, weight a * atEmb (φ a) z w (U i.1 i.2))-total p (row i)))

def family_raw : Family B N Quad (arch24 t N) (Fees.fee Fees.F) :=
  FeeBridge.family FeeBridge.match_f p (fun i => FeeBridge.perUnit Gain.f (raw i)) adjust
    (fun i => (∑ a∈places, weight a * atEmb (φ a) z w (U i.1 i.2))-total p (row i))
    (fun i => FeeBridge.raw_atPlaces FeeBridge.match_f (spectral i))
    (heights hN h2 pair h φ places weight nonneg unit p row adjust hloc)

include hN h2 pair h nonneg unit hloc spectral in
theorem admit_raw {test : ℕ → ℕ → ℕ → Quad → Test.Check}
    (read : FeeBridge.Reads p (fun i => FeeBridge.perUnit Gain.f (raw i)) adjust test) :
    Test.Admits B N (arch24 t N) (Fees.fee Fees.F) test :=
  ⟨family_raw hN h2 pair h φ places weight nonneg unit p row adjust hloc raw spectral,read⟩

end

end FC.Fibre.Infinity24
#print axioms FC.Fibre.Infinity24.family_raw
#print axioms FC.Fibre.Infinity24.admit_raw
