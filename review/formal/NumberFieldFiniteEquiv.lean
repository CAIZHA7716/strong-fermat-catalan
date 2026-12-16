import NumberFieldFiniteNorm
import Mathlib.RingTheory.Ideal.Int

/-! The disjoint union of the local fibers is the entire set of finite
places.  Reindexing below only uses summable families. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Spectral.Finite
open NumberField
variable (K : Type) [Field K] [NumberField K]

omit [NumberField K] in
theorem under_eq (q : Nat.Primes) (P : Over K q) :
    Ideal.absNorm (P.val.under ℤ)=q.val := by
  rw [← P.val.over_def (base q).asIdeal]
  change Ideal.absNorm (Ideal.span {(q.val:ℤ)})=_
  simp

def allIdeals : (Σ q : Nat.Primes, Over K q) ≃ IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  Equiv.ofBijective (fun a => place K a.1 a.2) (by
    constructor
    · rintro ⟨q,P⟩ ⟨r,Q⟩ h
      have he : P.val=Q.val := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
      have hr : q=r := by
        apply Subtype.ext
        change q.val=r.val
        rw [← under_eq K q P,← under_eq K r Q,he]
      subst r
      rw [show P=Q by exact Subtype.ext he]
    · intro w
      let _ : NeZero w.asIdeal := ⟨w.ne_bot⟩
      let q : Nat.Primes := ⟨Ideal.absNorm (w.asIdeal.under ℤ),Nat.absNorm_under_prime w.asIdeal⟩
      have h : w.asIdeal.LiesOver (base q).asIdeal := Int.liesOver_span_absNorm w.asIdeal
      let P : Over K q := ⟨w.asIdeal,w.isPrime,h⟩
      exact ⟨⟨q,P⟩,IsDedekindDomain.HeightOneSpectrum.ext rfl⟩)

def allPlaces : (Σ q : Nat.Primes, Over K q) ≃ FinitePlace K :=
  (allIdeals K).trans FinitePlace.equivHeightOneSpectrum.symm

theorem allPlaces_apply (q : Nat.Primes) (P : Over K q) : allPlaces K ⟨q,P⟩=abv K q P := rfl

def fiberSum (f : FinitePlace K → ℝ) (q : Nat.Primes) :=
  ∑ P : Over K q, f (abv K q P)

theorem fiber_eq (f : FinitePlace K → ℝ) (q : Nat.Primes) :
    fiberSum K f (rational q.val)=∑ P : Over K q, f (abv K q P) :=
  congrArg (fiberSum K f) (show rational q.val=q from rational_eq q.prop)

theorem tsum_finite {f : FinitePlace K → ℝ} (hf : Summable f) :
    (∑' q : ℕ, if q.Prime then fiberSum K f (rational q) else 0) =
      ∑' v : FinitePlace K, f v := by
  have hs := (allPlaces K).summable_iff.mpr hf
  calc
    _ = ∑' q : Nat.Primes, fiberSum K f (rational q.val) := by
      have ht := tsum_subtype {q : ℕ | q.Prime} (fun q => fiberSum K f (rational q))
      apply Eq.trans _ ht.symm
      apply tsum_congr
      intro q
      by_cases h : q.Prime <;> simp [h]
    _ = ∑' p : Σ q : Nat.Primes, Over K q, (f ∘ allPlaces K) p := by
      rw [hs.tsum_sigma]
      apply tsum_congr
      intro q
      rw [fiber_eq,tsum_fintype]
      rfl
    _ = _ := (allPlaces K).tsum_eq f

end FC.Fibre.Spectral.Finite
#print axioms FC.Fibre.Spectral.Finite.allPlaces
#print axioms FC.Fibre.Spectral.Finite.tsum_finite
