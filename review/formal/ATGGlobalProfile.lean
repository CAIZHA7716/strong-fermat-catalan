import ATGGlobalIntegrals

/-! Original frequency partitions and the measure du/u in W-capped.
This check covers every supported profile, not only the six numerical
ones. We also recover du/u², the diagonal, and the ordered reflection
term from the common partition. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet FeeBridge Fees MeasureTheory Real Set

variable {P : Gain.Profile} {I : Interval}

theorem supported (h : Positive.Supported P) : Match P (rev P) := by
  refine ⟨rfl,?_,?_,h.mass_pos⟩
  · intro I hi
    rw [rev,List.mem_reverse] at hi
    obtain ⟨J,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨ha,hab,hb⟩ := h.good J hj
    have ha' := zero_lt_one.trans_le ha
    have hb' := ha'.trans hab
    refine ⟨?_,(inv_lt_inv₀ hb' ha').mpr hab,inv_le_one_of_one_le₀ ha,?_⟩
    · rw [one_div]
      exact inv_anti₀ hb' hb
    · simp only [toSeg];split <;> norm_num
  · rw [Sorted,rev,List.pairwise_reverse,List.pairwise_map]
    apply h.sorted.imp_of_mem
    intro I J hi _ hij
    obtain ⟨h₀,h₁,_⟩ := h.good I hi
    exact inv_anti₀ ((zero_lt_one.trans_le h₀).trans h₁) hij

def widthB (I : Interval) := I.2.2*log (T I)

theorem pieceB (h : Proper I) :
    Evaluates (volume.restrict (Ioi (0:ℝ))) (fun z => oneAt I z/z) (widthB I) := by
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
  rfl

theorem massB_eval (h : Positive.Supported P) :
    Evaluates (volume.restrict (Ioi (0:ℝ))) (fun z => (Zero.orderAt P z:ℝ)/z)
      ((rev P).map widthB).sum := by
  have hb := list_integral (fun I z => oneAt I z/z) widthB (L:=rev P)
    (fun I hi => pieceB ((supported h).good I hi))
  simp_rw [←order_eq]
  simpa only [orderAt,div_eq_mul_inv,List.sum_map_mul_right] using hb

theorem massB_eq (h : Positive.Supported P) :
    Choice.massB P=((rev P).map widthB).sum := (massB_eval h).2

theorem costs (h : Positive.Supported P) :
    R (rev P)=(Gain.mass P:ℝ) ∧
    CP (rev P)=((rev P).map diagonal).sum+allpairs (rev P) common ∧
    opposite P=allpairs (rev P) reflected := by
  have hp := supported h
  refine ⟨total_eq P hp.good,CP_eq hp.good hp.sorted,?_⟩
  rw [opposite_eq,←upper_eq hp.good,signedReflection,upper]
  simp only [one_mul]

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.supported
#print axioms FC.Fibre.ATG.H.massB_eq
#print axioms FC.Fibre.ATG.H.costs
