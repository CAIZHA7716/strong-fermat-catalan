import XJetProject
import XJetLocal

/-! Compare the heights of precisely the marked rows used for the
finite estimates. The correction v(C)/12 is used once on each row
and the opposite normalization is removed at infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.X
open Jet Gain

def labels : Fin 12 ≃ Index := Fintype.equivOfCardEq (by simp [Index,PairIdx])

structure System (K : Type) [Field K] (A B C : ℕ) where
  r : Orbit K A B C
  p : Places A B
  extra : C.primeFactors ⊆ p.S
  v : ℕ → ℕ → Val K
  atPrime : ∀ q∈p.S, ∀ t∈p.above q, Normal (v q t) q
  places : Finset ℕ
  emb : ℕ → (K →+* ℂ)
  weight : ℕ → ℝ
  nonneg : ∀ t ∈ places, 0≤weight t
  mass : ∑ t ∈ places, weight t=1
  raw : Index → ℕ → ℕ → ℝ
  row : Index → ℕ → ℕ → ℝ
  actual : ∀ i, ∀ q∈p.S, ∀ t∈p.above q,
    (r.point i).content (v q t) = ↑(row i q t)
  spectral : ∀ i, FeeBridge.RawAt p f (raw i)
    ((∑ t∈places, weight t * (r.point i).infinity (emb t))-total p (row i))

namespace System
variable {K : Type} [Field K] {n A B C q : ℕ} {z w : ℝ} (s : System K A B C)

def gain (k : Index) := FeeBridge.perUnit f (s.raw k)
def adjust (k : Index) (q t : ℕ) := saved C q (s.row k q t)
def archAt (k : Index) := ∑ t∈s.places, s.weight t * (s.r.point k).infinity (s.emb t)
def height (k : Index) := s.archAt k-total s.p (s.row k)

theorem finite (k : Index) : total s.p (s.adjust k)=total s.p (s.row k)+lg C/12 := by
  unfold adjust saved
  rw [add_total s.p (s.row k) (fun q _ => ν q C/12)]
  congr 1
  rw [←log_factor_sum s.extra,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q hq
  unfold weighted ν Octic.m
  rw [←Finset.sum_mul,s.p.unitMass q hq,one_mul]
  ring

variable [CharZero K]

theorem arch_sum (h : Input n A B C) (hp : Projection A B C z w) :
    (∑ k, s.archAt k)=12*(arch A B C z w-lg C/12) := by
  unfold archAt
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,s.r.infinity_sum _ h hp]
  rw [←Finset.sum_mul,s.mass,one_mul]

theorem heights (h : Input n A B C) (hp : Projection A B C z w) :
    (∑ i, s.height (labels i))+(∑ i, total s.p (s.adjust (labels i))) =
      (Fintype.card (Fin 12):ℝ)*arch A B C z w := by
  rw [Equiv.sum_comp labels s.height,Equiv.sum_comp labels (fun k => total s.p (s.adjust k))]
  simp_rw [s.finite]
  unfold height
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,s.arch_sum h hp]
  simp [Index,PairIdx]
  ring

def family (h : Input n A B C) (hp : Projection A B C z w) :
    Family A B (Fin 12) (arch A B C z w) (Fees.fee Fees.F) where
  toPlaces := s.p
  gain := fun i => s.gain (labels i)
  adjust := fun i => s.adjust (labels i)
  height := fun i => s.height (labels i)
  compare i := FeeBridge.raw_compare FeeBridge.match_f (s.spectral (labels i))
  heights := (s.heights h hp).le

end System
end FC.Fibre.X
#print axioms FC.Fibre.X.System.heights
#print axioms FC.Fibre.X.System.family
