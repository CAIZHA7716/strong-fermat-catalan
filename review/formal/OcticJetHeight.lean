import OcticJetArch
import FeeBridgeFamily

/-! Aggregate the actual homogeneous rows at finite and infinite
places before taking local test bounds. Only the spectral comparison
for the chosen raw gain is assumed at this stage. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.Octic
open Jet Gain Mark

def adjust (q _t : ℕ) : ℝ := e q/4

structure System (K : Type) [Field K] [CharZero K] (B z : ℕ) (hz : 0<z) (U : ℂ) where
  r : Root K B z
  anchor : K →+* ℂ
  link : anchor r.i=Complex.I ∧ anchor r.U=U
  p : Places B (z^4)
  v : ℕ → ℕ → Val K
  atPrime : ∀ q∈p.S, ∀ t∈p.above q, Place (v q t) q
  places : Finset ℕ
  emb : ℕ → (K →+* ℂ)
  weight : ℕ → ℝ
  nonneg : ∀ t ∈ places, 0≤weight t
  mass : ∑ t ∈ places, weight t=1
  raw : PairIdx 4 → ℕ → ℕ → ℝ
  row : PairIdx 4 → ℕ → ℕ → ℝ
  actual : ∀ i, ∀ q∈p.S, ∀ t∈p.above q,
    (r.mark hz i).minRow (v q t) = ↑(row i q t)
  spectral : ∀ i, FeeBridge.RawAt p f3 (raw i)
    ((∑ t∈places, weight t * (r.mark hz i).infinity (emb t))-total p (row i))

variable {K : Type} [Field K] [CharZero K] {x z B q : ℕ} {U : ℂ} {hz : 0<z}

namespace System

variable (s : System K B z hz U)

def gain (i : PairIdx 4) := FeeBridge.perUnit f3 (s.raw i)

def archAt (i : PairIdx 4) := ∑ t∈s.places, s.weight t * (s.r.mark hz i).infinity (s.emb t)
def height (i : PairIdx 4) := s.archAt i-total s.p (s.row i)

theorem arch_sum (h : Input x z B) (hf : Fiber8 U B (z^4)) :
    (∑ i, s.archAt i)=(Fintype.card (PairIdx 4):ℝ)*(arch (z^4) U-lg (z^4)/8) := by
  unfold archAt
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,s.r.infinity_sum _ h hf]
  rw [←Finset.sum_mul,s.mass,one_mul]

theorem finite_at (h : Input x z B) (hq : q∈s.p.S) :
    (Fintype.card (PairIdx 4):ℝ)*(e q/4-m q (z^4)/8) ≤
    ∑ i, weighted s.p (s.row i) q := by
  unfold weighted
  rw [Finset.sum_comm]
  calc
    _ = (∑ t∈s.p.above q, s.p.weight q t) *
        ((Fintype.card (PairIdx 4):ℝ)*(e q/4-m q (z^4)/8)) := by rw [s.p.unitMass q hq,one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro t ht
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (s.r.finite_bound h (s.atPrime q hq t ht) (s.p.prime q hq) (fun i => s.row i q t)
          (fun i => s.actual i q hq t ht)) (s.p.nonneg q hq t ht)

theorem finite_sum (h : Input x z B) :
    (∑ _i : PairIdx 4, total s.p adjust) ≤ (∑ i, total s.p (s.row i))+
      (Fintype.card (PairIdx 4):ℝ)*(lg (z^4)/8) := by
  rw [← log_factor_sum s.p.right,Finset.sum_div,Finset.mul_sum]
  unfold total
  rw [Finset.sum_comm (s:=Finset.univ) (t:=s.p.S),
    Finset.sum_comm (s:=Finset.univ) (t:=s.p.S),←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have he : weighted s.p adjust q=e q/4 := by
    unfold weighted adjust
    rw [←Finset.sum_mul,s.p.unitMass q hq,one_mul]
  rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.sum_mul]
  have hh := mul_le_mul_of_nonneg_right (s.finite_at h hq) (lg_ge_zero q)
  unfold m at hh
  linarith only [hh]

theorem heights (h : Input x z B) (hf : Fiber8 U B (z^4)) :
    (∑ i, s.height i)+(∑ _i : PairIdx 4, total s.p adjust) ≤
      (Fintype.card (PairIdx 4):ℝ)*arch (z^4) U := by
  unfold height
  rw [Finset.sum_sub_distrib,s.arch_sum h hf]
  linarith only [s.finite_sum h]

def family (h : Input x z B) (hf : Fiber8 U B (z^4)) :
    Family B (z^4) (PairIdx 4) (arch (z^4) U) (Fees.fee Fees.F3) where
  toPlaces := s.p
  gain := s.gain
  adjust := fun _ => adjust
  height := s.height
  compare i := FeeBridge.raw_compare FeeBridge.match_f3 (s.spectral i)
  heights := s.heights h hf

end System
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.System.heights
#print axioms FC.Fibre.Octic.System.family
