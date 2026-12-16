import NumberFieldFiniteEquiv

/-! The spectral height specialized to the actual places is the usual
projective height for the chosen determinant-one archimedean metric.
The finite sum has finite support, including for a zero row entry. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Spectral.Finite
open NumberField
variable (K : Type) [Field K] [NumberField K]

theorem log_finite (x : K) :
    Function.HasFiniteSupport (fun v : FinitePlace K => Real.log (v x)) := by
  by_cases hx : x=0
  · simp [hx,Function.HasFiniteSupport]
  have hs := FinitePlace.hasFiniteMulSupport hx
  apply Set.Finite.subset hs
  intro v h
  change Real.log (v x)≠0 at h
  change v x≠1
  exact fun he => h (by rw [he,Real.log_one])

theorem pair_finite (x y : K) :
    Function.HasFiniteSupport (fun v : FinitePlace K => Real.log (max (v x) (v y))) := by
  apply Set.Finite.subset (Set.Finite.union (log_finite K x) (log_finite K y))
  intro v h
  change Real.log (max (v x) (v y))≠0 at h
  rcases le_total (v x) (v y) with h₁|h₁
  · rw [max_eq_right h₁] at h
    exact Or.inr h
  rw [max_eq_left h₁] at h
  exact Or.inl h

variable (B N A : ℕ)

theorem sumAll_eq (f : Jet.Val K → ℝ) (g : FinitePlace K → ℝ) (hg : Summable g)
    (he : ∀ q : Nat.Primes, ∀ P : Over K q, mass K q P * f (valuation K q P) * lg q.val =
      -g (abv K q P)/(Module.finrank ℚ K:ℝ)) :
    Tail.sumAll (withExtra K B N A).p (fun q l => f (val K q l)) =
      -(∑' v : FinitePlace K, g v)/(Module.finrank ℚ K:ℝ) := by
  rw [← tsum_finite K hg,← tsum_neg,← tsum_div_const,Tail.sumAll]
  apply tsum_congr
  intro q
  by_cases hq : q.Prime
  · rw [ite_eq_left hq,ite_eq_left hq]
    let p : Nat.Primes := ⟨q,hq⟩
    have ht : weighted (withExtra K B N A).p (fun r l => f (val K r l)) q =
        ∑ P : Over K p, mass K p P * f (valuation K p P) := weighted_eq K B N A p f
    have hs : fiberSum K g (rational q) = ∑ P : Over K p, g (abv K p P) := fiber_eq K g p
    rw [ht,hs,Finset.sum_mul,← Finset.sum_neg_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl (fun P _ => he p P)
  simp [hq]

def rowHeight (x y : K) :=
  ((∑ φ : K →+* ℂ, Real.log ‖Infinity24.applied (φ x) (φ y)‖) +
    (∑' v : FinitePlace K, Real.log (max (v x) (v y))))/(Module.finrank ℚ K:ℝ)

theorem height_row {I : Type} (z w : K) (X : I → K) (i : I) :
    height (withExtra K B N A) z w X i = rowHeight K (1-X i) (z-w*X i) := by
  have he := sumAll_eq K B N A (fun v => Jet.bottom v z w (X i))
    (fun v => Real.log (max (v (1-X i)) (v (z-w*X i))))
    (summable_of_hasFiniteSupport (pair_finite K _ _))
    (fun q P => log_bottom K q P z w (X i))
  rw [height_eq,he,rowHeight,neg_div,sub_neg_eq_add,add_div]
  simp_rw [Infinity24.atEmb_eq]

end FC.Fibre.Spectral.Finite
#print axioms FC.Fibre.Spectral.Finite.sumAll_eq
#print axioms FC.Fibre.Spectral.Finite.height_row
