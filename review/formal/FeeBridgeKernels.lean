import Costs
import Integrate

/-! The two archimedean kernels on a pair of positive-frequency
intervals. At touching endpoints the outer integral is evaluated by
integrability of log all the way to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set intervalIntegral Fees
variable {a b c d : ℝ}

theorem interior {f g : ℝ → ℝ} (hab : a≤b)
    (h : ∀ x, a<x → x<b → f x=g x) :
    (∫ x in a..b, f x)=(∫ x in a..b, g x) := by
  rw [integral_of_le hab,integral_of_le hab,integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => h x hx.1 hx.2)

theorem interior_integrable {f g : ℝ → ℝ} (hab : a≤b)
    (h : ∀ x, a<x → x<b → f x=g x)
    (hg : IntervalIntegrable g volume a b) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hg ⊢
  exact hg.congr_fun (fun x hx => (h x hx.1 hx.2).symm) measurableSet_Ioo

theorem log_minus (a b t : ℝ) :
    IntervalIntegrable (fun x => log (t-x)) volume a b := by
  simpa only [sub_sub_cancel] using
    (intervalIntegrable_log' (a:=t-a) (b:=t-b)).comp_sub_left t

theorem log_plus (a b t : ℝ) :
    IntervalIntegrable (fun x => log (t+x)) volume a b := by
  simpa only [add_sub_cancel_left] using
    (intervalIntegrable_log' (a:=t+a) (b:=t+b)).comp_add_left t

def kernel (same : Bool) (x y : ℝ) : ℝ :=
  if same then |x-y|⁻¹ else (x+y)⁻¹

def row (same : Bool) (c d x : ℝ) := ∫ y in c..d, kernel same x y

def rect (same : Bool) (a b c d : ℝ) :=
  ∫ x in a..b, row same c d x

theorem row_minus (hcd : c≤d) {x : ℝ} (hx : x<c) :
    row true c d x = log (d-x) - log (c-x) := by
  have h : row true c d x = ∫ y in c..d, (y-x)⁻¹ := by
    apply interior hcd
    intro y hy _
    simp only [kernel,ite_true,abs_sub_comm x y,abs_of_pos (sub_pos.mpr (hx.trans hy))]
  rw [h,integral_comp_sub_right (fun t : ℝ => t⁻¹),
    integral_inv_of_pos (sub_pos.mpr hx) (sub_pos.mpr (hx.trans_le hcd)),
    log_div (sub_pos.mpr (hx.trans_le hcd)).ne' (sub_pos.mpr hx).ne']

theorem row_plus (hc : 0<c) (hd : 0<d) {x : ℝ} (hx : 0<x) :
    row false c d x = log (d+x) - log (c+x) := by
  simp only [row,kernel,Bool.false_eq_true,ite_false]
  rw [integral_comp_add_left (fun t : ℝ => t⁻¹),
    integral_inv_of_pos (add_pos hx hc) (add_pos hx hd),
    log_div (add_pos hx hd).ne' (add_pos hx hc).ne',add_comm x d,add_comm x c]

theorem common_integrable (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    IntervalIntegrable (row true c d) volume a b := by
  apply interior_integrable hab _ ((log_minus a b d).sub (log_minus a b c))
  exact fun _ _ hx => row_minus hcd (hx.trans_le hbc)

theorem reflected_integrable (ha : 0<a) (hab : a≤b) (hc : 0<c) (hd : 0<d) :
    IntervalIntegrable (row false c d) volume a b := by
  apply interior_integrable hab _ ((log_plus a b d).sub (log_plus a b c))
  exact fun _ hx _ => row_plus hc hd (ha.trans hx)

theorem common_integral (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    rect true a b c d = ff (d-a)-ff (c-a)-ff (d-b)+ff (c-b) := by
  have he : rect true a b c d = ∫ x in a..b, log (d-x)-log (c-x) :=
    interior hab (fun _ _ hx => row_minus hcd (hx.trans_le hbc))
  rw [he,integral_sub (log_minus a b d) (log_minus a b c),
    integral_comp_sub_left log,integral_comp_sub_left log,integral_log,integral_log]
  unfold ff
  ring

theorem reflected_integral (ha : 0<a) (hab : a≤b) (hc : 0<c) (hd : 0<d) :
    rect false a b c d = ff (b+d)-ff (b+c)-ff (a+d)+ff (a+c) := by
  have he : rect false a b c d = ∫ x in a..b, log (d+x)-log (c+x) :=
    interior hab (fun _ hx _ => row_plus hc hd (ha.trans hx))
  rw [he,integral_sub (log_plus a b d) (log_plus a b c),
    integral_comp_add_left log,integral_comp_add_left log,integral_log,integral_log]
  rw [add_comm d a,add_comm d b,add_comm c a,add_comm c b]
  unfold ff
  ring

end FC.FeeBridge
#print axioms FC.FeeBridge.common_integral
#print axioms FC.FeeBridge.reflected_integral
#print axioms FC.FeeBridge.common_integrable
