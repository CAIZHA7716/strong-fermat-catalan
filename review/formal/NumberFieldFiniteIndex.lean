import NumberFieldFiniteOver

/-! Exact finite enumeration of the prime ideals over each rational prime.
Outside the prime indices and their finite fibers a harmless totalization
is used.  Every sum below only accesses the stated finite fibers. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Fibre.Spectral.Finite
variable (K : Type) [Field K] [NumberField K]

def rational (q : ℕ) : Nat.Primes :=
  if h : q.Prime then ⟨q,h⟩ else ⟨2,Nat.prime_two⟩

theorem rational_eq {q : ℕ} (hq : q.Prime) : rational q=⟨q,hq⟩ := by
  simp [rational,hq]
  rfl

def enumeration (q : Nat.Primes) : Fin (Fintype.card (Over K q)) ≃ Over K q :=
  (Fintype.equivFin _).symm

def above (q : ℕ) : Finset ℕ := Finset.range (Fintype.card (Over K (rational q)))

def prime (q : Nat.Primes) (n : ℕ) : Over K q :=
  enumeration K q ⟨n % Fintype.card (Over K q),Nat.mod_lt _ Fintype.card_pos⟩

def weight (q n : ℕ) : ℝ := mass K (rational q) (prime K (rational q) n)
def val (q n : ℕ) : Jet.Val K := valuation K (rational q) (prime K (rational q) n)

theorem normalized {q : ℕ} (hq : q.Prime) (n : ℕ) : Jet.Normal (val K q n) q := by
  have h : (rational q).val=q := by rw [rational_eq hq]
  have he : Jet.Normal (val K q n) (rational q).val := normal K _ (prime K (rational q) n)
  rwa [h] at he

theorem positive (q n : ℕ) : 0≤weight K q n := nonneg K _ _

theorem prime_fin (q : Nat.Primes) (i : Fin (Fintype.card (Over K q))) :
    prime K q i.val = enumeration K q i := by
  unfold prime
  apply congrArg (enumeration K q)
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem above_eq (q : Nat.Primes) :
    above K q.val = Finset.range (Fintype.card (Over K q)) :=
  congrArg (fun t : Nat.Primes => Finset.range (Fintype.card (Over K t))) (rational_eq q.prop)

theorem weight_eq (q : Nat.Primes) (n : ℕ) :
    weight K q.val n = mass K q (prime K q n) :=
  congrArg (fun t : Nat.Primes => mass K t (prime K t n)) (rational_eq q.prop)

theorem val_eq (q : Nat.Primes) (n : ℕ) :
    val K q.val n = valuation K q (prime K q n) :=
  congrArg (fun t : Nat.Primes => valuation K t (prime K t n)) (rational_eq q.prop)

theorem complete (q : Nat.Primes) (P : Over K q) :
    ∃! n, n∈above K q.val ∧ prime K q n=P := by
  rw [above_eq]
  obtain ⟨i,hi⟩ := (enumeration K q).surjective P
  refine ⟨i.val,⟨Finset.mem_range.mpr i.isLt,(prime_fin K q i).trans hi⟩,?_⟩
  rintro n ⟨hn,he⟩
  let k : Fin (Fintype.card (Over K q)) := ⟨n,Finset.mem_range.mp hn⟩
  exact congrArg Fin.val ((enumeration K q).injective
    (show enumeration K q k=enumeration K q i by rw [← prime_fin,hi];exact he))

theorem sum_eq (q : Nat.Primes) (f : Over K q → ℝ) :
    (∑ n∈above K q.val, weight K q.val n * f (prime K q n)) =
      ∑ P : Over K q, mass K q P * f P := by
  simp_rw [above_eq,weight_eq]
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [prime_fin]
  exact Equiv.sum_comp (enumeration K q) (fun P => mass K q P * f P)

theorem unitMass (q : ℕ) : ∑ n∈above K q, weight K q n=1 := by
  rw [above,← Fin.sum_univ_eq_sum_range]
  simp_rw [weight,prime_fin]
  rw [Equiv.sum_comp,sum_mass]

end FC.Fibre.Spectral.Finite
#print axioms FC.Fibre.Spectral.Finite.complete
#print axioms FC.Fibre.Spectral.Finite.normalized
#print axioms FC.Fibre.Spectral.Finite.sum_eq
#print axioms FC.Fibre.Spectral.Finite.unitMass
