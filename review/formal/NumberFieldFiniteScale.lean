import NumberFieldFiniteHeight

/-! Projective invariance follows from the number-field product formula.
This also checks the sign and normalizing factor at both kinds of place. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.Spectral.Finite
open NumberField Infinity24
variable {K : Type} [Field K] [NumberField K]

theorem prod_complex (x : K) :
    (∏ φ : K →+* ℂ, ‖φ x‖) = (|Algebra.norm ℚ x|:ℝ) := by
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ => ‖φ x‖)
    (fun φ => ‖φ x‖) (by intro φ; rfl),← norm_prod,← Algebra.norm_eq_prod_embeddings]
  rw [eq_ratCast,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_ratCast]

theorem product_formula {c : K} (hc : c≠0) :
    (∑ φ : K →+* ℂ, Real.log ‖φ c‖) +
      (∑' v : FinitePlace K, Real.log (v c)) = 0 := by
  rw [← Real.log_prod (fun φ _ => norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr hc)),
    prod_complex,tsum_eq_finsum (log_finite K c),
    ← Real.log_finprod (fun v : FinitePlace K => FinitePlace.pos_iff.mpr hc),
    FinitePlace.prod_eq_inv_abs_norm hc]
  simp

theorem applied_scale (a x y : ℂ) : applied (a*x) (a*y)=a • applied x y := by
  ext i
  fin_cases i <;> simp [applied_zero,applied_one] <;> ring

theorem applied_ne {x y : ℂ} (h : x≠0 ∨ y≠0) : ‖applied x y‖ ≠ 0 := by
  have hp : 0<‖applied x y‖^2 := by
    rw [applied_norm,rowSq]
    rcases h with hx|hy
    · have := norm_pos_iff.mpr hx
      positivity
    have := norm_pos_iff.mpr hy
    positivity
  exact fun he => by rw [he] at hp; norm_num at hp

omit [NumberField K] in
theorem arch_scale {c x y : K} (hc : c≠0) (h : x≠0 ∨ y≠0) (φ : K →+* ℂ) :
    Real.log ‖applied (φ (c*x)) (φ (c*y))‖ =
      Real.log ‖φ c‖ + Real.log ‖applied (φ x) (φ y)‖ := by
  rw [map_mul,map_mul,applied_scale,norm_smul,
    Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr hc))
      (applied_ne (h.imp (map_ne_zero φ).mpr (map_ne_zero φ).mpr))]

theorem finite_scale {c x y : K} (hc : c≠0) (h : x≠0 ∨ y≠0) (v : FinitePlace K) :
    Real.log (max (v (c*x)) (v (c*y))) =
      Real.log (v c) + Real.log (max (v x) (v y)) := by
  have hp : 0<v c := FinitePlace.pos_iff.mpr hc
  have ha : 0<max (v x) (v y) :=
    lt_max_iff.mpr (h.imp FinitePlace.pos_iff.mpr FinitePlace.pos_iff.mpr)
  rw [map_mul,map_mul,← mul_max_of_nonneg _ _ hp.le,Real.log_mul hp.ne' ha.ne']

theorem row_scale {c x y : K} (hc : c≠0) (h : x≠0 ∨ y≠0) :
    rowHeight K (c*x) (c*y)=rowHeight K x y := by
  unfold rowHeight
  simp_rw [arch_scale hc h,finite_scale hc h]
  rw [Finset.sum_add_distrib,
    (summable_of_hasFiniteSupport (log_finite K c)).tsum_add
      (summable_of_hasFiniteSupport (pair_finite K x y))]
  congr 1
  linear_combination product_formula hc

end FC.Fibre.Spectral.Finite
#print axioms FC.Fibre.Spectral.Finite.product_formula
#print axioms FC.Fibre.Spectral.Finite.row_scale
