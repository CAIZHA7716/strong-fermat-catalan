import ATGMarkTrace

/-! Reciprocal cells can approach zero in a long trace. The box integral proof of FeeBridgeProduct is reused with only positivity and strict ordering, dropping the fixed 1/5 endpoint restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six.Box
open Real FeeBridge Fees MeasureTheory Set intervalIntegral

def Ordered (I : Interval) := 0<I.1 ∧ I.1<I.2.1
variable {s : Bool} {I J : Interval} {u : ℝ} {L : List Interval}

theorem Ordered.left (h : Ordered I) : 0<I.1 := h.1
theorem Ordered.right (h : Ordered I) : 0<I.2.1 := h.1.trans h.2
theorem Ordered.inv_order (h : Ordered I) : I.2.1⁻¹≤I.1⁻¹ := inv_anti₀ h.left h.2.le

theorem slice_integrable (h : Ordered I) (hj : Ordered J)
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

theorem row_integrable (h : Ordered I) (hj : Ordered J) (he : s=true → I.2.1≤J.1) :
    IntegrableOn (Hrow s J.1 J.2.1) (inner I) volume := by
  rw [FeeBridge.inner,← intervalIntegrable_iff_integrableOn_Ioo_of_le h.inv_order]
  apply Hrect_integrable h.left h.2.le hj.left hj.right
  cases s
  · exact reflected_integrable h.left h.2.le hj.left hj.right
  · exact common_integrable h.2.le (he rfl) hj.2.le

theorem row_norm (s : Bool) (h : Ordered I) (hj : Ordered J) (hu : u ∈ inner I) :
    Hrow s J.1 J.2.1 u=∫ v in inner J, ‖Hdensity s (u,v)‖ := by
  rw [Hrow,integral_of_le hj.inv_order,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  change Hdensity s (u,v) = ‖Hdensity s (u,v)‖
  rw [Real.norm_eq_abs,abs_of_nonneg (density_pos s ((inv_pos.mpr h.right).trans hu.1)
    ((inv_pos.mpr hj.right).trans hv.1))]

theorem product_eval (h : Ordered I) (hj : Ordered J) (he : s=true → I.2.1≤J.1) :
    Evaluates (sq.restrict (box I J)) (Hdensity s) (Hrect s I.1 I.2.1 J.1 J.2.1) := by
  have open_eq (K : Interval) : volume.restrict (window K)=volume.restrict (inner K) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
  rw [FeeBridge.sq,FeeBridge.box,← Measure.prod_restrict,open_eq,open_eq]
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

theorem oneDensity_eval (h : Ordered I) (hj : Ordered J) :
    Evaluates (sq.restrict quad) (oneDensity I J)
      (I.2.2*J.2.2 * Hrect false I.1 I.2.1 J.1 J.2.1) := by
  have hd : oneDensity I J =
      (box I J).indicator (fun z => I.2.2*J.2.2 * Hdensity false z) := by
    funext z
    by_cases hu : z.1 ∈ window I <;> by_cases hv : z.2 ∈ window J <;>
      simp [oneDensity,oneAt,indicator,box,hu,hv]
  have hm : MeasurableSet (box I J) := measurableSet_Ico.prod measurableSet_Ico
  have hs : box I J ⊆ quad := fun z hz =>
    ⟨(inv_pos.mpr h.right).trans_le hz.1.1,(inv_pos.mpr hj.right).trans_le hz.2.1⟩
  have hev := product_eval (s:=false) h hj (by simp)
  have hi : IntegrableOn (fun z => I.2.2*J.2.2 * Hdensity false z) (box I J) sq :=
    hev.1.const_mul _
  rw [hd]
  refine ⟨(hi.integrable_indicator hm).integrableOn,?_⟩
  rw [setIntegral_indicator hm,inter_eq_self_of_subset_right hs,
    MeasureTheory.integral_const_mul,hev.2]

theorem whole_eval (h : ∀ I ∈ L, Ordered I) :
    Evaluates (sq.restrict quad) (whole L)
      (allpairs L (fun I J => I.2.2*J.2.2 * Hrect false I.1 I.2.1 J.1 J.2.1)) := by
  have hev := pair_integral oneDensity
    (fun I J => I.2.2*J.2.2 * Hrect false I.1 I.2.1 J.1 J.2.1)
    (L:=L) (fun I hi J hj => oneDensity_eval (h I hi) (h J hj))
  unfold whole
  simpa only [oneDensity,← order_mul] using hev


end FC.Fibre.ATG.H.Six.Box
#print axioms FC.Fibre.ATG.H.Six.Box.product_eval
#print axioms FC.Fibre.ATG.H.Six.Box.whole_eval
