import NumberFieldFiniteVal
import Mathlib.RingTheory.RamificationInertia.Basic

/-! Over each rational prime the actual prime ideals of the ring of
integers carry orders ord_P/e_P and masses e_P f_P/[K:ℚ]. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.Spectral.Finite
open IsDedekindDomain WithZero NumberField
variable (K : Type) [Field K] [NumberField K] (q : Nat.Primes)

abbrev Over := (base q).asIdeal.primesOver (𝓞 K)

theorem degree :
    (∑ P : Over K q, P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ) = Module.finrank ℚ K :=
  (Ideal.sum_ramification_inertia_eq_finrank (base q).asIdeal (𝓞 K)).trans
    (RingOfIntegers.rank K)

def mass (P : Over K q) : ℝ :=
  ((P.val.ramificationIdx ℤ:ℝ) * (P.val.inertiaDeg ℤ:ℝ))/(Module.finrank ℚ K:ℝ)

theorem nonneg (P : Over K q) : 0≤mass K q P := by unfold mass; positivity

theorem sum_mass : ∑ P : Over K q, mass K q P = 1 := by
  have h : 0<(Module.finrank ℚ K:ℝ) := by
    exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  unfold mass
  rw [← Finset.sum_div,div_eq_iff h.ne',one_mul]
  exact_mod_cast degree K q

def place (P : Over K q) : HeightOneSpectrum (𝓞 K) :=
  ⟨P.val,P.prop.1,Ideal.ne_bot_of_mem_primesOver (base q).ne_bot P.prop⟩

instance lies (P : Over K q) : (place K q P).asIdeal.LiesOver (base q).asIdeal := P.prop.2

theorem ram_pos (P : Over K q) : 0<P.val.ramificationIdx ℤ :=
  Ideal.ramificationIdx_pos_of_isDedekindDomain' P.val (base q).ne_bot

def valuation (P : Over K q) : Jet.Val K :=
  additive (P.val.ramificationIdx ℤ) ((place K q P).valuation K)

theorem restrict (P : Over K q) {n : ℕ} (hn : 0<n) :
    (place K q P).valuation K (n:K) =
      exp (-(n.factorization q.val:ℤ)) ^ P.val.ramificationIdx ℤ := by
  have he : (n:K)=algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) (n:ℤ)) := by simp
  rw [he,HeightOneSpectrum.valuation_of_algebraMap,
    ← HeightOneSpectrum.intValuation_liesOver (base q) (place K q P),base_nat q hn]
  rfl

theorem normal (P : Over K q) : Jet.Normal (valuation K q P) q.val := by
  intro n hn
  have hp : 0<(P.val.ramificationIdx ℤ:ℝ) := by exact_mod_cast ram_pos K q P
  rw [valuation,additive_apply,restrict K q P hn,← exp_nsmul,order_exp,
    WithTop.coe_eq_coe,Int.nsmul_eq_mul,Int.cast_mul,Int.cast_neg,Int.cast_natCast,
    Int.cast_natCast]
  field_simp

end FC.Fibre.Spectral.Finite
#print axioms FC.Fibre.Spectral.Finite.degree
#print axioms FC.Fibre.Spectral.Finite.sum_mass
#print axioms FC.Fibre.Spectral.Finite.normal
