import Refined23

/-! A simultaneous finite family of single-mark comparisons.
Individual marks carry one spectral inequality and a height. The placement of
the labels at each finite place may be any permutation. Transfers of
finite height corrections occur exactly once, before division by the degree. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Fibre
open Finset Refined

variable {ι : Type} [Fintype ι]

structure Places (B C : ℕ) where
  S : Finset ℕ
  left : B.primeFactors ⊆ S
  right : C.primeFactors ⊆ S
  two : 2∈S
  three : 3∈S
  prime : ∀ q∈S, Nat.Prime q
  above : ℕ → Finset ℕ
  weight : ℕ → ℕ → ℝ
  nonneg : ∀ q ∈ S, ∀ v ∈ above q, 0 ≤ weight q v
  unitMass : ∀ q ∈ S, ∑ v ∈ above q, weight q v = 1

variable {B C : ℕ} {H fee : ℝ}

def weighted (p : Places B C) (f : ℕ → ℕ → ℝ) (q : ℕ) :=
  ∑ v ∈ p.above q, p.weight q v * f q v

def total (p : Places B C) (f : ℕ → ℕ → ℝ) := ∑ q ∈ p.S, weighted p f q * lg q

structure Family (B C : ℕ) (ι : Type) [Fintype ι] (H fee : ℝ) extends Places B C where
  gain : ι → ℕ → ℕ → ℝ
  adjust : ι → ℕ → ℕ → ℝ
  height : ι → ℝ
  compare : ∀ i, total toPlaces (gain i) ≤ height i + fee
  heights : (∑ i, height i) + (∑ i, total toPlaces (adjust i)) ≤ (Fintype.card ι : ℝ)*H

def score (f : Family B C ι H fee) (i : ι) (q v : ℕ) := f.gain i q v + f.adjust i q v

def mean (f : Family B C ι H fee) (q : ℕ) :=
  (∑ i, weighted f.toPlaces (score f i) q) / (Fintype.card ι : ℝ)

def Meets (f : Family B C ι H fee) (target : ℕ → ℕ → ℕ → ι → ℝ) : Prop :=
  ∀ q ∈ f.S, ∀ v ∈ f.above q, ∃ σ : Equiv.Perm ι,
    ∀ i, target q (B.factorization q) (C.factorization q) i ≤ score f (σ i) q v

def Realized (B C : ℕ) (H fee : ℝ) (target : ℕ → ℕ → ℕ → ι → ℝ) :=
  ∃ f : Family B C ι H fee, Meets f target

theorem add_total (p : Places B C) (F G : ℕ → ℕ → ℝ) :
    total p (fun q v => F q v + G q v) = total p F + total p G := by
  simp only [total,weighted,mul_add,add_mul,Finset.sum_add_distrib]

theorem sum_mean (f : Family B C ι H fee) :
    (∑ q ∈ f.S, mean f q*lg q) =
      (∑ i, total f.toPlaces (score f i)) / (Fintype.card ι : ℝ) := by
  unfold mean total
  rw [Finset.sum_comm (s:=Finset.univ) (t:=f.S)]
  simp only [div_mul_eq_mul_div,← Finset.sum_div,← Finset.sum_mul]

theorem global [Nonempty ι] (f : Family B C ι H fee) :
    (∑ q ∈ f.S, mean f q * lg q) ≤ H + fee := by
  have hpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α:=ι)
  rw [sum_mean,div_le_iff₀ hpos]
  have h : ∀ i, total f.toPlaces (score f i) =
      total f.toPlaces (f.gain i)+total f.toPlaces (f.adjust i) :=
    fun i => add_total _ _ _
  simp_rw [h]
  have c := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => f.compare i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at c
  rw [Finset.sum_add_distrib]
  linarith only [c,f.heights]

theorem local_le [Nonempty ι] (f : Family B C ι H fee) {q : ℕ} (hq : q ∈ f.S)
    (z : ℝ) (h : ∀ v ∈ f.above q, (Fintype.card ι : ℝ)*z ≤ ∑ i, score f i q v) :
    z ≤ mean f q := by
  have hpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α:=ι)
  unfold mean weighted
  rw [le_div_iff₀ hpos,Finset.sum_comm]
  calc
    z * (Fintype.card ι : ℝ) =
        (∑ v ∈ f.above q, f.weight q v)*((Fintype.card ι : ℝ)*z) := by rw [f.unitMass q hq];ring
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun v hv => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h v hv) (f.nonneg q hq v hv))

theorem assemble [Nonempty ι] {target : ℕ → ℕ → ℕ → ι → ℝ}
    {lower : ℕ → ℕ → ℕ → ℝ} (h : Realized B C H fee target)
    (branches : ∀ q, Nat.Prime q →
      (Fintype.card ι : ℝ)*lower q (B.factorization q) (C.factorization q) ≤
      ∑ i, target q (B.factorization q) (C.factorization q) i) :
    Nonempty (Estimate B C lower (H+fee)) := by
  obtain ⟨f,h⟩ := h
  refine ⟨⟨f.S,f.left,f.right,f.two,f.three,mean f,global f,?_⟩⟩
  intro q hq
  apply local_le f hq
  intro v hv
  obtain ⟨σ,hσ⟩ := h q hq v hv
  apply (branches q (f.prime q hq)).trans
  rw [← Equiv.sum_comp σ (fun i => score f i q v)]
  exact Finset.sum_le_sum (fun i _ => hσ i)

end FC.Fibre
#print axioms FC.Fibre.assemble
