import Factor
import HeightPQ

/-! The special case P(d e)=1 of the prime-orders theorem.
All multiplicity checks reducing the quintic factor pair to it are proved here. -/
set_option autoImplicit false
namespace FC

def Full3 (a : ℕ) := ∀ p : ℕ, a.factorization p ≠ 0 → 3 ≤ a.factorization p
def Safe3 (a : ℕ) := ∀ p : ℕ, 5 ≤ p → a.factorization p ≠ 3

def PrimeOrderBound : Prop := ∀ A B C : ℕ, Primitive A B C →
    Full3 A → Full3 B → Full3 C → Safe3 B → Safe3 C → Box 65 A B C

theorem fac_pow (x n p : ℕ) : (x^n).factorization p=n*x.factorization p := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

theorem fac_small {g : ℕ} (hg : g=1 ∨ g=2) (p : ℕ) :
    g.factorization p = if g=2 ∧ p=2 then 1 else 0 := by
  rcases hg with rfl|rfl
  · simp
  · rw [Nat.prime_two.factorization,Finsupp.single_apply]
    simp [eq_comm]

theorem fullFive {d g u : ℕ} (hg : g=1 ∨ g=2) (hd : 0<d) (h : g^2*d = u^5) :
    Full3 d ∧ Safe3 d := by
  have hg2 : g^2≠0 := by rcases hg with rfl|rfl <;> decide
  have e (p : ℕ) : 2*(if g=2 ∧ p=2 then 1 else 0)+d.factorization p=5*u.factorization p := by
    have he := congrArg (fun n : ℕ => n.factorization p) h
    simp only [Nat.factorization_mul hg2 hd.ne',Finsupp.add_apply,fac_pow,fac_small hg] at he
    exact he
  constructor
  · intro p hp
    have h1 := e p
    split at h1 <;> omega
  · intro p hp
    have h1 := e p
    split at h1 <;> omega


theorem fullCube {g z : ℕ} (hg : g=1 ∨ g=2) (hz : 0<(3-g)*z^3)
    (h : g=2 ∨ 2 ∣ z) : Full3 ((3-g)*z^3) := by
  have h0 : z≠0 := by intro e; simp [e] at hz
  have h1 : z^3≠0 := pow_ne_zero _ h0
  have h2 : 3-g≠0 := by omega
  intro p
  rw [Nat.factorization_mul h2 h1,Finsupp.add_apply,fac_pow,fac_small (by omega : 3-g=1 ∨ 3-g=2)]
  split
  · next he =>
      have hd : p ∣ z := by rw [he.2]; omega
      have h3 : z.factorization p ≠ 0 := by
        rw [ne_eq,Nat.factorization_eq_zero_iff]
        have pp : Nat.Prime p := he.2.symm ▸ Nat.prime_two
        simp [pp,hd,h0]
      omega
  · omega

theorem box_of_prime_order (ord : PrimeOrderBound) {g z d e u v : ℕ}
    (hp : Factors.Pair 5 (z^3) g d e u v) (h : g=2 ∨ 2 ∣ z) :
    Box 65 ((3-g)*z^3) d e := by
  obtain ⟨hd,hd'⟩ := fullFive hp.gcdCase hp.prim.2.1 hp.dpow
  obtain ⟨he,he'⟩ := fullFive (Or.inl rfl : 1=1 ∨ (1:ℕ)=2) hp.prim.2.2.1
    (u:=v) (by simpa using hp.epow)
  exact ord _ _ _ hp.prim (fullCube hp.gcdCase hp.prim.1 h) hd he hd' he'

end FC
#print axioms FC.box_of_prime_order
