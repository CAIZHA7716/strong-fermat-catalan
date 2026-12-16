import ATGGlobalDerivative

/-! At all but finitely many places of a number field every allowed
first coefficient of a fixed algebraic number is integral. The
exceptional set is independent of both the lift and its target field. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral NumberField Filter Polynomial

variable {K : Type} [Field K] [NumberField K] {x : K}

theorem eventually_unit (hx : x≠0) :
    ∀ᶠ v : Site K in cofinite, Eqv (val v) x 0 := by
  have hf := FinitePlace.hasFiniteMulSupport hx
  rw [eventually_cofinite]
  apply (hf.preimage (Finite.allPlaces K).injective.injOn).subset
  rintro ⟨q,P⟩ hn
  change Finite.abv K q P x≠1
  intro he
  have h := Finite.log_value K q P x
  rw [he,Real.log_one,neg_zero,zero_div] at h
  have he' : 0<(P.val.ramificationIdx ℤ:ℝ) := by exact_mod_cast Finite.ram_pos K q P
  have hf' : 0<(P.val.inertiaDeg ℤ:ℝ) := by exact_mod_cast P.val.inertiaDeg_pos ℤ
  have hd : 0<(Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hm : 0<Finite.mass K q P := div_pos (mul_pos he' hf') hd
  have hl : 0<lg q.val := Real.log_pos (by exact_mod_cast q.prop.one_lt)
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hl.ne')).resolve_left hm.ne'
  obtain ⟨d,hv⟩ := Jet.finite (Finite.valuation K q P) hx
  rw [Gauss.ord,show Finite.valuation K q P x=↑d from hv,WithTop.untop₀_coe] at hz
  exact hn (hz ▸ hv)

theorem eventually_ge (x : K) :
    ∀ᶠ v : Site K in cofinite, Ge (val v) x 0 := by
  by_cases h : x=0
  · subst x
    exact Eventually.of_forall (fun v => Ge.zero (val v) 0)
  exact (eventually_unit h).mono fun _ hh => hh.ge

theorem eventually_rat (K : Type) [Field K] [NumberField K] (c : ℚ) :
    ∀ᶠ v : Site K in cofinite, Regular (val v) (c:K) := by
  have hn : (c.den:K)≠0 := by exact_mod_cast c.den_ne_zero
  rw [Rat.cast_def]
  exact (eventually_unit hn).mono fun v hv =>
    (reg_int (val v) c.num).unitDiv (reg_nat _ c.den) hv

theorem eventually_chain (x : K) (f : Polynomial ℚ) :
    ∀ᶠ v : Site K in cofinite, Chain (val v) x (aeval x f) (aeval x (derivative f)) := by
  induction f using Polynomial.induction_on with
  | C c =>
    rw [derivative_C,aeval_C,map_zero,eq_ratCast]
    exact (eventually_rat K c).mono (fun _ h => h.chain x)
  | add f g ih ik =>
    filter_upwards [ih,ik] with v hf hg
    rw [derivative_add,map_add,map_add]
    exact hf.add hg
  | monomial n a ih =>
    filter_upwards [ih,eventually_ge x] with v hf hx
    rw [pow_succ,←mul_assoc]
    generalize Polynomial.C a * Polynomial.X^n = f at hf ⊢
    rw [derivative_mul,derivative_X,map_add,map_mul,map_mul,map_mul,aeval_X,map_one]
    exact hf.mul (Chain.id hx)

theorem eventually_regular (x : K) :
    ∀ᶠ v : Site K in cofinite, Regular (val v) x := by
  have hs : (minpoly ℚ x).Separable := Algebra.IsSeparable.isSeparable ℚ x
  have hm := minpoly.aeval ℚ x
  have hn := hs.aeval_derivative_ne_zero hm
  filter_upwards [eventually_chain x (minpoly ℚ x),eventually_unit hn,eventually_ge x]
    with v h hd hx
  rw [hm] at h
  exact h.root hd hx

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.eventually_unit
#print axioms FC.Fibre.ATG.H.eventually_regular
