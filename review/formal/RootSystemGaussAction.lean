import NumberFieldFinite
import Mathlib.NumberTheory.RamificationInertia.Galois

/-! Covariance of finite places under a ring-of-integers automorphism.
Membership in every prime-ideal power determines the entire integral
valuation, including the value at zero. Both e and f are invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Spectral.Finite
open NumberField IsDedekindDomain WithZero
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] {q : Nat.Primes}
  (g : 𝓞 K ≃ₐ[ℤ] 𝓞 K) (P : Over K q)

theorem mass_smul : mass K q (g • P)=mass K q P := by
  change ((↑((g • P.val).ramificationIdx ℤ):ℝ)*↑((g • P.val).inertiaDeg ℤ))/
    ↑(Module.finrank ℚ K) = _
  rw [Ideal.ramificationIdx_smul,Ideal.inertiaDeg_smul]
  rfl

omit [NumberField K] in
theorem powered (a : 𝓞 K) (n : ℕ) :
    g a ∈ (g • P.val)^n ↔ a ∈ P.val^n := by
  have h : (g • P.val)^n = g • P.val^n := by
    rw [Ideal.pointwise_smul_def,Ideal.pointwise_smul_def,Ideal.map_pow]
  rw [h,←AlgEquiv.smul_def,Ideal.smul_mem_pointwise_smul_iff]

theorem integral_covariance (a : 𝓞 K) :
    (place K q (g • P)).intValuation (g a)=(place K q P).intValuation a := by
  have bound (n : ℕ) :
      (place K q (g • P)).intValuation (g a) ≤ exp (-(n:ℤ)) ↔
      (place K q P).intValuation a ≤ exp (-(n:ℤ)) := by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
      HeightOneSpectrum.intValuation_le_pow_iff_mem]
    exact powered g P a n
  by_cases ha : a=0
  · simp [ha]
  have hga : g a≠0 := fun he => ha (g.injective (he.trans (map_zero g).symm))
  have e := HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity (place K q P) ha
  have e' := HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity (place K q (g • P)) hga
  exact le_antisymm (((bound _).mpr e.le).trans e.ge) (((bound _).mp e'.le).trans e'.ge)

theorem order_covariance (a : 𝓞 K) :
    valuation K q (g • P) (algebraMap (𝓞 K) K (g a))=
      valuation K q P (algebraMap (𝓞 K) K a) := by
  rw [valuation,valuation,additive_apply,additive_apply,
    HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.valuation_of_algebraMap,
    integral_covariance]
  exact congrArg (fun e => order e ((place K q P).intValuation a))
    (Ideal.ramificationIdx_smul ℤ P.val g)

theorem integral_translate (σ : Gal(K/ℚ)) {a : K} (ha : IsIntegral ℤ a) :
    valuation K q (galRestrict ℤ ℚ K (𝓞 K) σ • P) (σ a)=valuation K q P a := by
  let b : 𝓞 K := ⟨a,ha⟩
  have h := order_covariance (galRestrict ℤ ℚ K (𝓞 K) σ) P b
  rw [algebraMap_galRestrict_apply] at h
  exact h

theorem translate (σ : Gal(K/ℚ)) (a : K) :
    valuation K q (galRestrict ℤ ℚ K (𝓞 K) σ • P) (σ a)=valuation K q P a := by
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) a
  let g := galRestrict ℤ ℚ K (𝓞 K) σ
  rw [map_div₀,←algebraMap_galRestrict_apply ℤ,←algebraMap_galRestrict_apply ℤ,
    valuation,valuation,additive_apply,additive_apply,Valuation.map_div,Valuation.map_div]
  simp only [HeightOneSpectrum.valuation_of_algebraMap,integral_covariance]
  rw [show (g • P).val.ramificationIdx ℤ = P.val.ramificationIdx ℤ from
    Ideal.ramificationIdx_smul ℤ P.val g]

end FC.Fibre.Spectral.Finite
#print axioms FC.Fibre.Spectral.Finite.mass_smul
#print axioms FC.Fibre.Spectral.Finite.order_covariance
#print axioms FC.Fibre.Spectral.Finite.integral_translate
#print axioms FC.Fibre.Spectral.Finite.translate
