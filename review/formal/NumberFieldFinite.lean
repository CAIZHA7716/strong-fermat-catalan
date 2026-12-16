import NumberFieldFiniteIndex

/-! A genuine family of all places of a number field, with the displayed
weights and a chosen finite support for positive columns.  The support can
also contain the prime divisors of one extra integer. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.Spectral.Finite
variable (K : Type) [Field K] [NumberField K] (B N A : ℕ)

def support := B.primeFactors ∪ N.primeFactors ∪ insert 2 (insert 3 A.primeFactors)

theorem support_prime : ∀ q∈support B N A, Nat.Prime q := by
  simp only [support,Finset.mem_union,Finset.mem_insert]
  rintro q ((h|h)|rfl|rfl|h)
  · exact (Nat.mem_primeFactors.mp h).1
  · exact (Nat.mem_primeFactors.mp h).1
  · exact Nat.prime_two
  · exact Nat.prime_three
  exact (Nat.mem_primeFactors.mp h).1

def finitePlaces : Places B N where
  S := support B N A
  left := fun _ h => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))
  right := fun _ h => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))
  two := by simp [support]
  three := by simp [support]
  prime := support_prime B N A
  above := above K
  weight := weight K
  nonneg := fun q _ l _ => positive K q l
  unitMass := fun q _ => unitMass K q

def withExtra : PlacesData K B N :=
  Arch.places (finitePlaces K B N A) (val K)
    (fun _ hq l _ => normalized K hq l) (fun q _ l _ => positive K q l)

def places : PlacesData K B N := withExtra K B N 1

theorem extra : A.primeFactors ⊆ (withExtra K B N A).p.S := by
  intro q h
  change q∈support B N A
  simp [support,h]

theorem places_support :
    (places K B N).p.S = B.primeFactors ∪ N.primeFactors ∪ {2,3} := by
  change support B N 1=_
  simp [support]

theorem weighted_eq (q : Nat.Primes) (f : Jet.Val K → ℝ) :
    weighted (withExtra K B N A).p (fun r l => f ((withExtra K B N A).v r l)) q.val =
      ∑ P : Over K q, mass K q P * f (valuation K q P) := by
  change (∑ n∈above K q.val, weight K q.val n * f (val K q.val n))=_
  simp_rw [val_eq]
  exact sum_eq K q (fun P => f (valuation K q P))

theorem height_eq {I : Type} (z w : K) (X : I → K) (i : I) :
    height (withExtra K B N A) z w X i =
      (∑ φ : K →+* ℂ, Infinity24.atEmb φ z w (X i))/(Module.finrank ℚ K:ℝ) -
        Tail.sumAll (withExtra K B N A).p (fun q l => Jet.bottom (val K q l) z w (X i)) :=
  Arch.height_eq _ _ _ _ z w X i

end FC.Fibre.Spectral.Finite
#print axioms FC.Fibre.Spectral.Finite.places
#print axioms FC.Fibre.Spectral.Finite.weighted_eq
#print axioms FC.Fibre.Spectral.Finite.height_eq
