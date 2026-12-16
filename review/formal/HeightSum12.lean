import HeightSum12Arch
import HeightSum12Finite

/-! A common exact twelve-point identity for the five PQ plans and
the fourth-power split. There is no hypothesis on prime exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Fibre.Infinity12
open Real Jet Mark
variable {K : Type} [Field K] [CharZero K] {z w : K}
    {A B C : ℕ} {j : ℚ} {X : PairIdx 6 → K} {U : ℂ} {ι : Type*}

def height (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (p : Places B C) (v : ℕ → ℕ → Val K) (z w : K) (X : PairIdx 6 → K) (i : PairIdx 6) :=
  (∑ a∈places, weight a*Infinity24.atEmb (φ a) z w (X i))-total p (row v z w X i)

theorem heights (hp : Primitive A B C) (hr : Ratio12 A B C j) (hf : fiber12 U j)
    (pair : Eisen z w) (o : Orbit j X)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (unit : ∑ a∈places, weight a=1) (p : Places B C) (v : ℕ → ℕ → Val K)
    (nv : ∀ q∈p.S, ∀ a∈p.above q, Normal (v q a) q) :
    (∑ i, height φ places weight p v z w X i) + (∑ i, total p (adjust v z w X C i)) =
      (Fintype.card (PairIdx 6):ℝ)*outer12 C U := by
  have hd : Fintype.card (PairIdx 6)=12 := by simp [PairIdx]
  unfold height
  rw [Finset.sum_sub_distrib,weighted C pair o hf φ places weight unit,hd,Nat.cast_ofNat]
  linarith only [finite_sum hp hr o p v nv z w]

section
variable {P : Gain.Profile} {L : List Fees.Interval}
    (m : FeeBridge.Match P L)
    (hp : Primitive A B C) (hr : Ratio12 A B C j) (hf : fiber12 U j)
    (pair : Eisen z w) (o : Orbit j X)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (unit : ∑ a∈places, weight a=1) (p : Places B C) (v : ℕ → ℕ → Val K)
    (nv : ∀ q∈p.S, ∀ a∈p.above q, Normal (v q a) q)
    (raw : PairIdx 6 → ℕ → ℕ → ℝ)
    (spectral : ∀ i, FeeBridge.RawAt p P (raw i) (height φ places weight p v z w X i))

def family_raw : Family B C (PairIdx 6) (outer12 C U) (Fees.fee L) :=
  FeeBridge.family m p (fun i => FeeBridge.perUnit P (raw i)) (adjust v z w X C)
    (height φ places weight p v z w X) (fun i => FeeBridge.raw_atPlaces m (spectral i))
    (heights hp hr hf pair o φ places weight unit p v nv).le

include m hp hr hf pair o unit nv spectral in
theorem admit_raw {test : ℕ → ℕ → ℕ → PairIdx 6 → Test.Check}
    (read : FeeBridge.Reads p (fun i => FeeBridge.perUnit P (raw i)) (adjust v z w X C) test) :
    Test.Admits B C (outer12 C U) (Fees.fee L) test :=
  ⟨family_raw m hp hr hf pair o φ places weight unit p v nv raw spectral,read⟩
end
end FC.Fibre.Infinity12
#print axioms FC.Fibre.Infinity12.heights
#print axioms FC.Fibre.Infinity12.family_raw
#print axioms FC.Fibre.Infinity12.admit_raw
