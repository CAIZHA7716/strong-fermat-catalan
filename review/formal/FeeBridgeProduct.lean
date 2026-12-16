import FeeBridgeLists
import Mathlib.MeasureTheory.Integral.Prod

/-! Product-measure version of the two original kernels. For a touching
corner the inner density need only be integrable almost everywhere.
The outer majorant is the exact integral of the nonnegative row. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set intervalIntegral Fees

def box (I J : Interval) := window I ×ˢ window J
def sq : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
def Hdensity (s : Bool) (z : ℝ × ℝ) := kernel s z.1 z.2/(z.1*z.2)
def inner (I : Interval) := Ioo I.2.1⁻¹ I.1⁻¹
variable {s : Bool} {I J : Interval} {u v : ℝ}

theorem measurable_density (s : Bool) : Measurable (Hdensity s) := by
  unfold Hdensity
  cases s <;> simp only [kernel,Bool.false_eq_true,ite_false,ite_true,
    ← Real.norm_eq_abs] <;> fun_prop

theorem density_pos (s : Bool) (hu : 0<u) (hv : 0<v) :
    0≤Hdensity s (u,v) := by
  cases s <;> simp only [Hdensity,kernel,Bool.false_eq_true,ite_false,ite_true] <;>
    positivity

theorem Proper.inv_order (h : Proper I) : I.2.1⁻¹≤I.1⁻¹ := inv_anti₀ h.left h.2.1.le

theorem slice_integrable (h : Proper I) (hj : Proper J)
    (he : s=true → I.2.1≤J.1) (hu : u ∈ inner I) :
    IntegrableOn (fun v => Hdensity s (u,v)) (inner J) volume := by
  have hup := (inv_pos.mpr h.right).trans hu.1
  let A := Icc J.2.1⁻¹ J.1⁻¹
  have hv : ∀ v ∈ A, 0<v := fun v hv => (inv_pos.mpr hj.right).trans_le hv.1
  have hc : ContinuousOn (fun v => kernel s u v) A := by
    cases s
    · simp only [kernel,Bool.false_eq_true,ite_false]
      exact (continuousOn_const.add continuousOn_id).inv₀
        (fun v h' => (add_pos hup (hv v h')).ne')
    · have hle := inv_anti₀ h.right (he rfl)
      simp only [kernel,ite_true]
      exact (continuousOn_const.sub continuousOn_id).abs.inv₀ (fun v h' =>
        (abs_pos.mpr (sub_pos.mpr ((h'.2.trans hle).trans_lt hu.1)).ne').ne')
  have hf : ContinuousOn (fun v => Hdensity s (u,v)) A :=
    hc.div (continuousOn_const.mul continuousOn_id)
      (fun v h' => (mul_pos hup (hv v h')).ne')
  exact hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem row_integrable (h : Proper I) (hj : Proper J) (he : s=true → I.2.1≤J.1) :
    IntegrableOn (Hrow s J.1 J.2.1) (inner I) volume := by
  rw [inner,← intervalIntegrable_iff_integrableOn_Ioo_of_le h.inv_order]
  apply Hrect_integrable h.left h.2.1.le hj.left hj.right
  cases s
  · exact reflected_integrable h.left h.2.1.le hj.left hj.right
  · exact common_integrable h.2.1.le (he rfl) hj.2.1.le

theorem row_norm (s : Bool) (h : Proper I) (hj : Proper J) (hu : u ∈ inner I) :
    Hrow s J.1 J.2.1 u=∫ v in inner J, ‖Hdensity s (u,v)‖ := by
  rw [Hrow,integral_of_le hj.inv_order,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  change Hdensity s (u,v) = ‖Hdensity s (u,v)‖
  rw [Real.norm_eq_abs,abs_of_nonneg (density_pos s ((inv_pos.mpr h.right).trans hu.1)
    ((inv_pos.mpr hj.right).trans hv.1))]

theorem product_eval (h : Proper I) (hj : Proper J) (he : s=true → I.2.1≤J.1) :
    Evaluates (sq.restrict (box I J)) (Hdensity s) (Hrect s I.1 I.2.1 J.1 J.2.1) := by
  have open_eq (K : Interval) : volume.restrict (window K)=volume.restrict (inner K) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
  rw [sq,box,← Measure.prod_restrict,open_eq,open_eq]
  have hi : Integrable (Hdensity s)
      ((volume.restrict (inner I)).prod (volume.restrict (inner J))) := by
    apply (integrable_prod_iff (measurable_density s).aestronglyMeasurable).mpr
    refine ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem (s:=inner I) measurableSet_Ioo] with u hu
      exact slice_integrable h hj he hu
    · exact (row_integrable h hj he).congr_fun
        (fun u hu => row_norm s h hj hu) measurableSet_Ioo
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,Hrect,integral_of_le h.inv_order,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u _
  rw [Hrow,integral_of_le hj.inv_order,integral_Ioc_eq_integral_Ioo]
  rfl

end FC.FeeBridge
#print axioms FC.FeeBridge.product_eval
