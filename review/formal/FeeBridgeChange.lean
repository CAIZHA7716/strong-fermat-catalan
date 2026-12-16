import FeeBridgeKernels

/-! Positive frequencies carry dB(u)=du/u and dR(u)=du/u².
The substitution x = 1/u reverses both endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set intervalIntegral Fees
variable {a b c d u v : ℝ}

theorem inv_cont (ha : 0<a) (hb : 0<b) :
    ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) :=
  continuousOn_inv₀.mono (subset_compl_singleton_iff.mpr (notMem_uIcc_of_lt ha hb))

theorem inv_diff (ha : 0<a) (hb : 0<b) :
    ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivAt (fun y : ℝ => y⁻¹) (-(x^2)⁻¹) x :=
  fun _ hx => hasDerivAt_inv ((lt_min ha hb).trans hx.1).ne'

theorem inv_dec :
    ∀ x ∈ Ioo (min a b) (max a b), -(x^2)⁻¹ ≤ 0 :=
  fun _ _ => neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _))

theorem reciprocal (ha : 0<a) (hb : 0<b) (g : ℝ → ℝ) :
    (∫ u in b⁻¹..a⁻¹, g u⁻¹/u^2) = ∫ x in a..b, g x := by
  have h := integral_comp_mul_deriv_of_deriv_nonpos (g:=g)
    (inv_cont (inv_pos.mpr hb) (inv_pos.mpr ha))
    (inv_diff (inv_pos.mpr hb) (inv_pos.mpr ha)) inv_dec
  simp only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,
    inv_inv,← div_eq_mul_inv] at h
  rw [integral_symm a b] at h
  exact neg_injective h

theorem reciprocal_integrable (ha : 0<a) (hb : 0<b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun u => g u⁻¹/u^2) volume b⁻¹ a⁻¹ := by
  have h := integrable_comp_mul_deriv_iff_of_deriv_nonpos (g:=g)
    (inv_cont (inv_pos.mpr hb) (inv_pos.mpr ha))
    (inv_diff (inv_pos.mpr hb) (inv_pos.mpr ha)) inv_dec
  simp only [Function.comp_apply,mul_neg,inv_inv,← div_eq_mul_inv] at h
  have hn : IntervalIntegrable (-(fun x : ℝ => g x⁻¹/x^2)) volume b⁻¹ a⁻¹ :=
    h.mpr hg.symm
  simpa only [neg_neg] using hn.neg

theorem density (s : Bool) (hu : 0<u) (hv : 0<v) :
    kernel s u v/(u*v)=kernel s u⁻¹ v⁻¹/v^2/u^2 := by
  cases s
  · have h : u⁻¹+v⁻¹ = (u+v)/(u*v) := by field_simp;ring
    simp only [kernel,Bool.false_eq_true,ite_false,h,inv_div]
    field_simp
  · have h : |u⁻¹-v⁻¹| = |u-v|/(u*v) := by
      rw [show u⁻¹-v⁻¹=(v-u)/(u*v) by field_simp,abs_div,abs_of_pos (mul_pos hu hv),
        abs_sub_comm v u]
    simp only [kernel,ite_true,h,inv_div]
    by_cases hz : |u-v|=0
    · simp [hz]
    field_simp

/-- Original positive-frequency kernels with both dB factors. -/
def Hrow (s : Bool) (c d u : ℝ) :=
  ∫ v in d⁻¹..c⁻¹, kernel s u v/(u*v)

def Hrect (s : Bool) (a b c d : ℝ) :=
  ∫ u in b⁻¹..a⁻¹, Hrow s c d u

theorem Hrow_eq (s : Bool) (hc : 0<c) (hd : 0<d) (hu : 0<u) :
    Hrow s c d u = row s c d u⁻¹/u^2 := by
  unfold Hrow row
  rw [← reciprocal hc hd (kernel s u⁻¹),← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro v hv
  exact density s hu ((lt_min (inv_pos.mpr hd) (inv_pos.mpr hc)).trans_le hv.1)

theorem Hrect_eq (s : Bool) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    Hrect s a b c d = rect s a b c d := by
  unfold Hrect rect
  rw [← reciprocal ha hb (row s c d)]
  apply intervalIntegral.integral_congr
  intro u hu
  exact Hrow_eq s hc hd ((lt_min (inv_pos.mpr hb) (inv_pos.mpr ha)).trans_le hu.1)

theorem Hrect_integrable {s : Bool} (ha : 0<a) (hab : a≤b) (hc : 0<c) (hd : 0<d)
    (h : IntervalIntegrable (row s c d) volume a b) :
    IntervalIntegrable (Hrow s c d) volume b⁻¹ a⁻¹ := by
  apply interior_integrable (inv_anti₀ ha hab) _ (reciprocal_integrable ha (ha.trans_le hab) h)
  exact fun _ hu _ => Hrow_eq s hc hd ((inv_pos.mpr (ha.trans_le hab)).trans hu)

theorem Hcommon (ha : 0<a) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    Hrect true a b c d = ff (d-a)-ff (c-a)-ff (d-b)+ff (c-b) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  exact (Hrect_eq true ha hb hc (hc.trans_le hcd)).trans (common_integral hab hbc hcd)

theorem Hreflected (ha : 0<a) (hab : a≤b) (hc : 0<c) (hd : 0<d) :
    Hrect false a b c d = ff (b+d)-ff (b+c)-ff (a+d)+ff (a+c) :=
  (Hrect_eq false ha (ha.trans_le hab) hc hd).trans (reflected_integral ha hab hc hd)

end FC.FeeBridge
#print axioms FC.FeeBridge.Hcommon
#print axioms FC.FeeBridge.Hreflected
#print axioms FC.FeeBridge.Hrect_integrable
