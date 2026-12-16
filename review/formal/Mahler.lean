import Mathlib.Analysis.Polynomial.MahlerMeasure
import Basis

/-! Archimedean bound for the 24-preimage polynomial.
Landau's inequality improves the triangle bound 2064 to 1249. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FC.Mahler
open Polynomial Real

def coverPoly (b c : ℂ) : Polynomial ℂ :=
  C (-c)*X^24 + C (28*c-64*b)*X^18 + C (-270*c)*X^12 +
  C (972*c)*X^6 + C (-729*c)*X^0

theorem eval_poly (b c U : ℂ) : (coverPoly b c).eval U =
    c*((U^6-1)*(9-U^6)^3)-64*b*U^18 := by
  rw [twentyfour_expansion]
  simp only [coverPoly,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

def pts : Finset ℕ := {0,6,12,18,24}

theorem support_cover (b c : ℂ) : (coverPoly b c).support ⊆ pts := by
  intro i hi
  by_contra hn
  simp [pts] at hn
  rw [Polynomial.mem_support_iff] at hi
  simp only [coverPoly,coeff_add,coeff_C_mul_X_pow,hn.1,hn.2.1,hn.2.2.1,
    hn.2.2.2.1,hn.2.2.2.2,ite_false,add_zero] at hi
  contradiction

theorem sq_sum (b c : ℂ) :
    (∑ i ∈ (coverPoly b c).support, ‖(coverPoly b c).coeff i‖^2) =
      ‖c‖^2+‖28*c-64*b‖^2+(270*‖c‖)^2+(972*‖c‖)^2+(729*‖c‖)^2 := by
  change (coverPoly b c).sum (fun _ a => ‖a‖^2) = _
  rw [sum_eq_of_subset _ (by simp) (support_cover b c)]
  simp only [coverPoly,coeff_add,coeff_C_mul_X_pow]
  norm_num [pts,norm_mul]
  ring

theorem measure_bound {b c : ℂ} {M : ℝ} (hb : ‖b‖≤M) (hc : ‖c‖≤M) :
    (coverPoly b c).mahlerMeasure ≤ 1249*M := by
  have hM := (norm_nonneg c).trans hc
  have hi : ‖28*c-64*b‖ ≤ 92*M := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    norm_num
    linarith
  apply (mahlerMeasure_le_sqrt_sum_sq_norm_coeff _).trans
  rw [sq_sum]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg c) hc 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
  nlinarith only [h1,h2,sq_nonneg M]

theorem log_bound {b c : ℂ} {M : ℝ} (hb : ‖b‖≤M) (hc : ‖c‖≤M) (hn : c≠0) :
    (coverPoly b c).logMahlerMeasure ≤ log M+log 1249 := by
  have hm : 0<M := (norm_pos_iff.mpr hn).trans_le hc
  have hz : coverPoly b c≠0 := by
    intro h
    have hh := congrArg (fun p : Polynomial ℂ => p.coeff 24) h
    simp only [coverPoly,coeff_add,coeff_C_mul_X_pow] at hh
    norm_num at hh
    exact hn hh
  have hpos : 0 < (coverPoly b c).mahlerMeasure := mahlerMeasure_pos_of_ne_zero hz
  rw [logMahlerMeasure_eq_log_MahlerMeasure,add_comm,←log_mul (by norm_num) hm.ne']
  exact log_le_log hpos (measure_bound hb hc)

end FC.Mahler
#print axioms FC.Mahler.eval_poly
#print axioms FC.Mahler.log_bound
