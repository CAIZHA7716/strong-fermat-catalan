import NumberFieldFinite
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! The logarithmic finite-place term, recalculated in Mathlib's
product-formula absolute values.  The factor e cancels precisely once.
The local row identity includes the case of a zero coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.Spectral.Finite
open NumberField
variable (K : Type) [Field K] [NumberField K] (q : Nat.Primes) (P : Over K q)

def abv : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm (place K q P)

theorem ideal_norm : Ideal.absNorm P.val=q.val^P.val.inertiaDeg ℤ := by
  let _ : P.val.LiesOver (Ideal.span {(q.val:ℤ)}) := P.prop.2
  exact (Ideal.pow_inertiaDeg q.val P.val).symm

theorem log_value (x : K) :
    mass K q P * Gauss.ord (valuation K q P) x * lg q.val =
      -Real.log (abv K q P x)/(Module.finrank ℚ K:ℝ) := by
  by_cases hx : x=0
  · simp [hx,Gauss.ord,AddValuation.map_zero]
  have ht : (place K q P).valuation K x≠0 := by simpa using hx
  have hp : 0<(P.val.ramificationIdx ℤ:ℝ) := by exact_mod_cast ram_pos K q P
  have hn : Ideal.absNorm (place K q P).asIdeal=q.val^P.val.inertiaDeg ℤ :=
    ideal_norm K q P
  rw [abv,FinitePlace.equivHeightOneSpectrum_symm_apply,FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def,WithZeroMulInt.toNNReal_neg_apply _ ht,
    NNReal.coe_zpow,NNReal.coe_natCast,Real.log_zpow,hn,Nat.cast_pow,Real.log_pow,
    Gauss.ord,valuation,additive_apply,order,ite_eq_right ht,WithTop.untop₀_coe,mass,lg]
  field_simp

theorem ordered {x y : K} (h : (place K q P).valuation K x ≤ (place K q P).valuation K y) :
    valuation K q P y ≤ valuation K q P x ∧ abv K q P x ≤ abv K q P y := by
  refine ⟨order_anti _ h,?_⟩
  simp only [abv,FinitePlace.equivHeightOneSpectrum_symm_apply,FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  exact (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal (place K q P))).monotone h

theorem log_pair (x y : K) :
    mass K q P * (min (valuation K q P x) (valuation K q P y)).untop₀ * lg q.val =
      -Real.log (max (abv K q P x) (abv K q P y))/(Module.finrank ℚ K:ℝ) := by
  rcases le_total ((place K q P).valuation K x) ((place K q P).valuation K y) with h|h
  · obtain ⟨hv,ha⟩ := ordered K q P h
    rw [min_eq_right hv,max_eq_right ha]
    exact log_value K q P y
  obtain ⟨hv,ha⟩ := ordered K q P h
  rw [min_eq_left hv,max_eq_left ha]
  exact log_value K q P x

theorem log_bottom (z w x : K) :
    mass K q P * Jet.bottom (valuation K q P) z w x * lg q.val =
      -Real.log (max (abv K q P (1-x)) (abv K q P (z-w*x)))/(Module.finrank ℚ K:ℝ) :=
  log_pair K q P (1-x) (z-w*x)

end FC.Fibre.Spectral.Finite
#print axioms FC.Fibre.Spectral.Finite.log_value
#print axioms FC.Fibre.Spectral.Finite.log_pair
#print axioms FC.Fibre.Spectral.Finite.log_bottom
