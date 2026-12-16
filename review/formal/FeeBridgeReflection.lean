import FeeBridgeProduct

/-! Reflection on the full marked square, including self-pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set Fees

def quad := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
def oneDensity (I J : Interval) (z : ℝ × ℝ) :=
  oneAt I z.1 * oneAt J z.2 * Hdensity false z
def whole (L : List Interval) (z : ℝ × ℝ) :=
  orderAt L z.1 * orderAt L z.2 * Hdensity false z
def upper (L : List Interval) :=
  (∫ z in quad, whole L z ∂sq)/4
def signedReflection (L : List Interval) (η : ℝ × ℝ → ℝ) :=
  (∫ z in quad, η z * whole L z ∂sq)/4

variable {I J : Interval} {L : List Interval}

theorem oneDensity_eval (h : Proper I) (hj : Proper J) :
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

theorem whole_eval (h : Good L) :
    Evaluates (sq.restrict quad) (whole L)
      (allpairs L (fun I J => I.2.2*J.2.2 * Hrect false I.1 I.2.1 J.1 J.2.1)) := by
  have hev := pair_integral oneDensity
    (fun I J => I.2.2*J.2.2 * Hrect false I.1 I.2.1 J.1 J.2.1)
    (L:=L) (fun I hi J hj => oneDensity_eval (h I hi) (h J hj))
  unfold whole
  simpa only [oneDensity,← order_mul] using hev

theorem upper_eq (h : Good L) : upper L=allpairs L reflected := by
  rw [upper,(whole_eval h).2,div_eq_mul_inv,← allpairs_mul]
  apply allpairs_congr
  intro I hi J hj
  rw [← far_eq (h I hi) (h J hj),far]
  ring

theorem order_nonneg (h : Good L) (u : ℝ) : 0≤orderAt L u := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨I,hi,rfl⟩ := List.mem_map.mp hx
  by_cases hu : u ∈ window I
  · simpa only [oneAt,indicator_of_mem hu] using (h I hi).2.2.2
  · simp [oneAt,hu]

theorem sign_le (h : Good L) (η : ℝ × ℝ → ℝ) (hm : Measurable η)
    (hb : ∀ z ∈ quad, |η z|≤1) : signedReflection L η ≤ upper L := by
  have hi := (whole_eval h).1
  have hs : MeasurableSet quad := measurableSet_Ioi.prod measurableSet_Ioi
  have hn (z : ℝ × ℝ) (hz : z ∈ quad) : 0≤whole L z :=
    mul_nonneg (mul_nonneg (order_nonneg h z.1) (order_nonneg h z.2))
      (density_pos false hz.1 hz.2)
  have he : ∀ᵐ z ∂sq.restrict quad, ‖η z * whole L z‖ ≤ whole L z := by
    filter_upwards [ae_restrict_mem hs] with z hz
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn z hz)]
    exact mul_le_of_le_one_left (hn z hz) (hb z hz)
  have hint : Integrable (fun z => η z * whole L z) (sq.restrict quad) :=
    hi.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) he
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ)≤4)
  apply integral_mono_ae hint hi
  filter_upwards [he] with z hz
  exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hz)

end FC.FeeBridge
#print axioms FC.FeeBridge.upper_eq
#print axioms FC.FeeBridge.sign_le
