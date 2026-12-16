import PrimeOrder
import Costs

/-!
Small A in the (2,5,6) split: do not invoke the theorem on primes
of order three. Instead use the same D cover in both parity cases.
The source rates, increments, exceptional saving at m=3 and the two
inequalities below are external geometric inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FC.Uniform
open Real Factors

/-- Each odd prime order is either zero or at least five. The only positive
order below five possible at 2 is three. -/
def Admissible (m q : ℕ) : Prop := m=0 ∨ (q=2 ∧ m=3) ∨ 5 ≤ m

theorem pair_orders {d g u : ℕ} (hg : g=1 ∨ g=2) (hd : 0<d) (h : g^2*d=u^5)
    (q : ℕ) : Admissible (d.factorization q) q := by
  have hg2 : g^2≠0 := by rcases hg with rfl|rfl <;> decide
  have he := congrArg (fun n : ℕ => n.factorization q) h
  simp only [Nat.factorization_mul hg2 hd.ne',Finsupp.add_apply,fac_pow,fac_small hg] at he
  unfold Admissible
  split at he <;> omega

def rateD (r t : ℝ) (m : ℕ) :=
  if m=0 then 0 else if m=3 then 3*r + 0.2383 else 4*r+((m:ℝ)-4)*t/2

theorem rates {m q : ℕ} (hm : Admissible m q) :
    0.12694*m ≤ rateD 0.12199 0.29349 m ∧ 0.05165*m ≤ rateD 0.05112 0.107545 m := by
  rcases hm with rfl|⟨_,rfl⟩|hm
  · norm_num [rateD]
  · norm_num [rateD]
  · have hmr : (5:ℝ) ≤ m := by exact_mod_cast hm
    simp only [rateD,show m≠0 by omega,show m≠3 by omega,ite_false]
    constructor <;> linarith only [hmr]

structure Dihedral (A B C : ℕ) where
  S : Finset ℕ
  suppB : B.primeFactors ⊆ S
  suppC : C.primeFactors ⊆ S
  two : 2 ∈ S
  three : 3 ∈ S
  gain : ℕ → ℝ
  globalBound : ∑ q ∈ S, gain q * lg q ≤ ht A B C/6 + 0.313 + log 3/4 + Fees.fee Fees.D
  localBound : ∀ q ∈ S, rateD 0.12199 0.29349 (B.factorization q) +
    rateD 0.05112 0.107545 (C.factorization q) ≤ gain q +
      (if q=2 then 1/39 else 0) + (if q=3 then 7/78 else 0)

theorem dihedral_bound {A B C : ℕ} (s : Dihedral A B C)
    (hf : ∀ q, Admissible (B.factorization q) q ∧ Admissible (C.factorization q) q) :
    0.12694*lg B ≤ (ht A B C/6 + 0.313 + log 3/4 - 0.256040 - 0.05165*lg C)
        + (1/39)*log 2 + (7/78)*log 3 := by
  let g := fun q => s.gain q - 0.05165*(C.factorization q:ℝ)
  have h : Ledger B C 1 0.12694 0 (1/39) (7/78)
      (ht A B C/6 + 0.313 + log 3/4 - 0.256040 - 0.05165*lg C) := by
    refine ⟨s.S,s.suppB,s.suppC,s.two,s.three,g,?_,?_⟩
    · simp only [g,sub_mul,mul_assoc]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,log_factor_sum s.suppC]
      linarith only [s.globalBound,Fees.costD]
    · intro q hq
      have h1 := (rates (hf q).1).1
      have h2 := (rates (hf q).2).2
      have h3 := s.localBound q hq
      simp only [g,ite_self]
      linarith only [h1,h2,h3]
  simpa only [zero_mul,add_zero] using h.combine (by decide)

theorem pair_admissible {g z d e u v : ℕ} (hp : Pair 5 (z^3) g d e u v) (q : ℕ) :
    Admissible ((max d e).factorization q) q ∧ Admissible ((min d e).factorization q) q := by
  have hd := pair_orders hp.gcdCase hp.prim.2.1 hp.dpow q
  have he := pair_orders (Or.inl rfl : 1=1 ∨ (1:ℕ)=2) hp.prim.2.2.1 (u:=v)
    (by simpa using hp.epow) q
  rcases le_total d e with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact ⟨he,hd⟩
  · rw [max_eq_left h,min_eq_right h]
    exact ⟨hd,he⟩

end FC.Uniform
#print axioms FC.Uniform.pair_admissible
#print axioms FC.Uniform.dihedral_bound
