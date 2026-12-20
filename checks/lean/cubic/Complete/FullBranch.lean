import Dispatch
import KernelCover

namespace SFC3.Complete
open SFC3.Lattice SFC3.Kernel

variable {m d u : ℕ} {N D a b B : ℤ}

abbrev Support (m : ℕ) := ↥m.primeFactors
def primes (m : ℕ) (i : Support m) : ℕ := i.val
def orders (m : ℕ) (i : Support m) : ℕ := m.factorization i.val

theorem sixfold (h : Decomposition N D d u m) : Full 6 m := by
  intro p hp hpm
  rw [h.m_eq] at hpm ⊢
  by_cases hd : p ∣ d
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
  · have hu := (hp.dvd_mul.mp hpm).resolve_left (fun he => hd (hp.dvd_of_dvd_pow he))
    exact dvd_mul_of_dvd_right (h.outside p hp hd hu) _

theorem support_factors (h : Full 6 m) : Factors (primes m) (orders m) := by
  have hp (i : Support m) : Nat.Prime i.val ∧ i.val ∣ m ∧ m ≠ 0 :=
    Nat.mem_primeFactors.mp i.property
  have he (i : Support m) : 6 ≤ orders m i :=
    ((hp i).1.pow_dvd_iff_le_factorization (hp i).2.2).mp (h _ (hp i).1 (hp i).2.1)
  exact ⟨fun i => (hp i).1, fun _ _ e => Subtype.ext e,
    fun i => le_trans (by decide) (he i), fun i _ => le_trans (by decide) (he i)⟩

theorem support_target (hm : 0 < m) : target (primes m) (orders m) = (m:ℤ) := by
  have he : (∏ i : Support m, i.val ^ m.factorization i.val) = m := by
    exact (Finset.prod_attach m.primeFactors (fun p => p ^ m.factorization p)).trans
      (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  unfold target primes orders
  exact_mod_cast he

/-- The representative and the kernel rows are conclusions. Only the packet for
    that particular branch remains conditional. -/
theorem full12_branch (hn : N ≠ 0) (full : Full12 N) (ha : 0 < a) (hb : b ≠ 0)
    (hu : |b| < B) (cop : Int.gcd b N = 1) (eq : a^2+b^3 = N) :
    ∃ (D : ℤ) (d u m : ℕ), Decomposition N D d u m ∧
      ∃ G : Cubic ℤ, Candidate D G ∧ Representative a b D m G ∧
        ∃ R : Support m → Row, Branch G (primes m) (orders m) R a b D m B := by
  obtain ⟨D,d,u,m,h⟩ := decompose hn full
  have s : Solution a b D m B := ⟨ha,hb,hu,by rw [h.eq]; exact cop,eq.trans h.eq.symm⟩
  exact ⟨D,d,u,m,h,from_solution (support_factors (sixfold h)) (support_target h.m_pos)
    h.nonzero s⟩

/-- An explicit sufficient coverage obligation. No implication from a universal
    property of packets to the existence of a packet is used. -/
theorem full12_output (hn : N ≠ 0) (full : Full12 N) (ha : 0 < a) (hb : b ≠ 0)
    (hu : |b| < B) (cop : Int.gcd b N = 1) (eq : a^2+b^3 = N)
    (supply : ∀ (D : ℤ) (d u m : ℕ), Decomposition N D d u m →
      ∀ G, Candidate D G → ∀ R : Support m → Row,
        (∀ i, Fits G (primes m i) (orders m i) (R i)) → Nonempty (Packet G R D m B)) :
    ∃ (D : ℤ) (d u m : ℕ), Decomposition N D d u m ∧
      ∃ G : Cubic ℤ, Candidate D G ∧ ∃ (R : Support m → Row) (c : Packet G R D m B),
        (a,b,N) ∈ c.out := by
  obtain ⟨D,d,u,m,h,G,hg,_,R,fit,_,_,out⟩ := full12_branch hn full ha hb hu cop eq
  obtain ⟨c⟩ := supply D d u m h G hg R fit
  exact ⟨D,d,u,m,h,G,hg,R,c,by rw [← h.eq]; exact out c⟩

end SFC3.Complete
