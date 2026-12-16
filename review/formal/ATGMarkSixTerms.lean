import ATGMarkSixArch
import ATGMarkSixJump

/-! Exact finite expressions for the two scalar moments and the real quadratic form of a complete trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees MeasureTheory Set

def ρ (T : ℕ) := ∑ m ∈ Finset.Icc 1 T,δ m/m
def bLog (T : ℕ) := -∑ m ∈ Finset.Icc 1 T,δ m*log m
def aReal (T : ℕ) :=
  ∑ m ∈ Finset.Icc 1 T,δ m*∑ n ∈ Finset.Icc 1 T,δ n*ker (ξ m) (ξ n)

variable {I : Interval} {N : ℕ}

theorem firstMoment (h : Box.Ordered I) :
    Evaluates (volume.restrict (Ioi (0:ℝ))) (fun z => oneAt I z / z^2) (edge id I) := by
  have hd : (fun z => oneAt I z / z^2)=(window I).indicator (fun z => I.2.2/z^2) := by
    funext z
    by_cases hu : z∈window I <;> simp [oneAt,indicator,hu]
  have hs : window I ⊆ Ioi (0:ℝ) := fun z hz => (inv_pos.mpr h.right).trans_le hz.1
  have hi : IntegrableOn (fun z => I.2.2/z^2) (window I) volume :=
    cut_integrable (inv_pos.mpr h.right) _ _
  rw [hd]
  refine ⟨(hi.integrable_indicator measurableSet_Ico).integrableOn,?_⟩
  rw [setIntegral_indicator (show MeasurableSet (window I) from measurableSet_Ico),
    inter_eq_self_of_subset_right hs,
    window,cut_contact h.left h.right,max_eq_right (sub_nonneg.mpr h.2.le)]
  rfl

theorem logMoment (h : Box.Ordered I) :
    Evaluates (volume.restrict (Ioi (0:ℝ))) (fun z => oneAt I z/z) (edge log I) := by
  have hd : (fun z => oneAt I z/z)=(window I).indicator (fun z => I.2.2*z⁻¹) := by
    funext z
    by_cases hu : z∈window I <;> simp [oneAt,indicator,hu,div_eq_mul_inv]
  have hs : window I ⊆ Ioi (0:ℝ) := fun z hz => (inv_pos.mpr h.right).trans_le hz.1
  have hc : ContinuousOn (fun z : ℝ => I.2.2*z⁻¹) (Icc I.2.1⁻¹ I.1⁻¹) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun _ hz =>
      ((inv_pos.mpr h.right).trans_le hz.1).ne'))
  have hi : IntegrableOn (fun z : ℝ => I.2.2*z⁻¹) (window I) volume :=
    hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [hd]
  refine ⟨(hi.integrable_indicator measurableSet_Ico).integrableOn,?_⟩
  rw [setIntegral_indicator (show MeasurableSet (window I) from measurableSet_Ico),
    inter_eq_self_of_subset_right hs,window,MeasureTheory.integral_const_mul,
    integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le h.inv_order,
    integral_inv_of_pos (inv_pos.mpr h.right) (inv_pos.mpr h.left)]
  rw [log_div (inv_pos.mpr h.left).ne' (inv_pos.mpr h.right).ne',log_inv,log_inv,edge]
  ring

theorem ρ_eq (h : 6∣N+1) : R (Trace.pieces N)=ρ (N+1) := by
  have hev := list_integral (fun I z => oneAt I z / z^2) (edge id)
    (L:=Trace.pieces N) (fun I hi => firstMoment ((cell_prop N).1 I hi).1)
  rw [edges h] at hev
  simpa only [R,ρ,ξ,id_eq,orderAt,div_eq_mul_inv,List.sum_map_mul_right] using hev.2

theorem b_eq (h : 6∣N+1) : Trace.B N=bLog (N+1) := by
  have hev := list_integral (fun I z => oneAt I z/z) (edge log)
    (L:=Trace.pieces N) (fun I hi => logMoment ((cell_prop N).1 I hi).1)
  rw [edges h] at hev
  unfold Trace.B
  simp_rw [←Trace.at_pieces]
  simpa only [bLog,ξ,log_inv,mul_neg,Finset.sum_neg_distrib,orderAt,
    div_eq_mul_inv,List.sum_map_mul_right] using hev.2

theorem a_eq (h : 6∣N+1) : Trace.A N=aReal (N+1) := by
  let f (a : ℝ) := ∑ n ∈ Finset.Icc 1 (N+1),δ n * ker a (ξ n)
  have row (I : Interval) :
      ((Trace.pieces N).map (rect ker I)).sum = edge f I := by
    let g (b : ℝ) := I.2.2*(ker I.2.1 b-ker I.1 b)
    have hr : rect ker I=edge g := by
      funext J
      unfold rect edge g
      ring
    rw [hr,edges h,edge]
    simp only [f,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    unfold g
    ring
  rw [A_eval,allpairs]
  simp_rw [row]
  exact edges h f

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.ρ_eq
#print axioms FC.Fibre.ATG.H.Six.b_eq
#print axioms FC.Fibre.ATG.H.Six.a_eq
