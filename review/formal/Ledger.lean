import Basis
import Mathlib.Data.Nat.Factorization.Basic

/-! Summing the prime-by-prime input. The set S and all local and global
bounds are hypotheses. We prove the conversion into height inequalities. -/
set_option autoImplicit false
noncomputable section
namespace FC
open Real

def rare (C t : ℕ) : ℝ :=
  ∑ q ∈ C.primeFactors, if C.factorization q = t then lg q else 0

lemma lg_ge_zero (n : ℕ) : 0 ≤ lg n := by
  by_cases h : n = 0
  · simp [lg,h]
  · have hn : 1 ≤ n := by omega
    exact Real.log_nonneg (by exact_mod_cast hn)

lemma lg_le {m n : ℕ} (h : m ≤ n) : lg m ≤ lg n := by
  by_cases hm : m=0
  · simpa [hm,lg] using lg_ge_zero n
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) (by exact_mod_cast h)

theorem log_factor_sum {n : ℕ} {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    (∑ q ∈ S, (n.factorization q:ℝ)*lg q) = lg n := by
  unfold lg
  rw [Real.log_nat_eq_sum_factorization n]
  symm
  apply Finset.sum_subset hs
  intro q _ hq
  have hzero : n.factorization q=0 := Finsupp.notMem_support_iff.mp hq
  simp [hzero]

theorem rare_sum {n t : ℕ} {S : Finset ℕ} (ht : 0 < t) (hs : n.primeFactors ⊆ S) :
    (∑ q ∈ S, if n.factorization q=t then lg q else 0) = rare n t := by
  symm
  apply Finset.sum_subset hs
  intro q _ hq
  have hzero : n.factorization q=0 := Finsupp.notMem_support_iff.mp hq
  exact ite_eq_right (by omega)

theorem rare_bound (C t : ℕ) : t * rare C t ≤ lg C := by
  unfold rare
  rw [Finset.mul_sum, ← log_factor_sum (S:=C.primeFactors) (Finset.Subset.refl _)]
  apply Finset.sum_le_sum
  intro q _
  split
  · next h => rw [h]
  · simp only [mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (lg_ge_zero _)

theorem rare_absent {n t : ℕ} (x : ℕ) (ht : 0 < t) (hn : t < n) :
    rare (x^n) t = 0 := by
  unfold rare
  apply Finset.sum_eq_zero
  intro q _
  have hne : (x^n).factorization q ≠ t := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    intro h
    have hdiv : n ∣ t := ⟨_,h.symm⟩
    have := Nat.le_of_dvd ht hdiv
    omega
  exact ite_eq_right hne

theorem rare_at_three {C t : ℕ}
    (h : ∀ q ∈ C.primeFactors, C.factorization q=t → q=3) :
    rare C t ≤ Real.log 3 := by
  have H : rare C t ≤ ∑ q ∈ C.primeFactors, if q = 3 then lg q else 0 := by
    apply Finset.sum_le_sum
    intro q hq
    split
    · next hval => rw [h q hq hval]; simp
    · split
      · exact lg_ge_zero _
      · exact le_rfl
  by_cases h3 : 3 ∈ C.primeFactors
  · simpa [h3,lg] using H
  · have h0 : rare C t ≤ 0 := by simpa [h3] using H
    linarith [Real.log_three_gt_d9]

/-- The freely chosen finite set includes 2,3 and all the relevant primes.
g q is the average normalized gain including finite height corrections.
The two inequalities must be proved by the external geometric argument. -/
structure Ledger (B C t : ℕ) (rate loss L₂ L₃ rhs : ℝ) where
  S : Finset ℕ
  supportB : B.primeFactors ⊆ S
  supportC : C.primeFactors ⊆ S
  two : 2 ∈ S
  three : 3 ∈ S
  g : ℕ → ℝ
  comparison : ∑ q ∈ S, g q * lg q ≤ rhs
  localBound : ∀ q ∈ S,
    rate * (B.factorization q:ℝ) ≤ g q +
      (if C.factorization q=t then loss else 0) +
      (if q=2 then L₂ else 0) + (if q=3 then L₃ else 0)

theorem Ledger.combine {B C t : ℕ} {r μ l₂ l₃ rhs : ℝ}
    (s : Ledger B C t r μ l₂ l₃ rhs) (ht : 0 < t) :
    r * lg B ≤ rhs + μ * rare C t + l₂ * Real.log 2 + l₃ * Real.log 3 := by
  have hs :
      (∑ q ∈ s.S, r*((B.factorization q:ℝ)*lg q)) ≤
      ∑ q ∈ s.S, (s.g q*lg q + μ*(if C.factorization q=t then lg q else 0) +
        (if q=2 then l₂ * lg q else 0) + (if q=3 then l₃ * lg q else 0)) := by
    apply Finset.sum_le_sum
    intro q hq
    have h := mul_le_mul_of_nonneg_right (s.localBound q hq) (lg_ge_zero q)
    simpa only [add_mul, ite_mul, zero_mul, mul_ite, mul_zero, mul_assoc] using h
  rw [← Finset.mul_sum, log_factor_sum s.supportB, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    rare_sum ht s.supportC] at hs
  have h2 : lg 2 = Real.log 2 := by simp [lg]
  have h3 : lg 3 = Real.log 3 := by simp [lg]
  simp only [Finset.sum_ite_eq', s.two, s.three, ite_true, h2,h3] at hs
  linarith only [hs,s.comparison]

end FC
#print axioms FC.Ledger.combine
#print axioms FC.rare_absent
