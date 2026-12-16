import FeeBridgeReflection

/-! Assembly of the exact normalized comparison cost for one constant
mark. Same-side pairs occur once. Reflection uses every ordered pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set Fees

def same (I J : Interval) :=
  -(I.2.2*J.2.2)/2 * (∫ z in box I J, Hdensity true z ∂sq)

def sameCross : List Interval → ℝ
  | [] => 0
  | I::L => (L.map (same I)).sum + sameCross L

def CP (L : List Interval) := (L.map diag).sum + sameCross L
def R (L : List Interval) := ∫ z in Ioi (0:ℝ), orderAt L z / z^2
def exactCost (L : List Interval) :=
  (CP L + upper L + charges L)/(2*R L)

variable {I J : Interval} {L : List Interval}

theorem same_eq (h : Proper I) (hj : Proper J) (he : I.2.1≤J.1) :
    same I J=common I J := by
  rw [same,(product_eval h hj (fun _ => he)).2,← near_eq h hj he]
  rfl

theorem common_rev (he : I.1<J.2.1) : common J I=0 := by
  obtain ⟨a,b,k⟩ := I
  obtain ⟨c,d,r⟩ := J
  change a<d at he
  simp only [common,not_le.mpr he,ite_false]

theorem sameCross_eq (h : Good L) (hs : Sorted L) : sameCross L=allpairs L common := by
  induction L with
  | nil => simp [sameCross,allpairs]
  | cons I L ih =>
    obtain ⟨hs₀,hs₁⟩ := List.pairwise_cons.mp hs
    have hi := h I List.mem_cons_self
    have hl : Good L := fun J hj => h J (List.mem_cons_of_mem _ hj)
    have h₁ : L.map (same I)=L.map (common I) :=
      List.map_congr_left fun J hj => same_eq hi (hl J hj) (hs₀ J hj)
    have h₂ : (L.map fun J => common J I) = L.map fun _ => (0:ℝ) :=
      List.map_congr_left fun J hj =>
        common_rev ((hi.2.1.trans_le (hs₀ J hj)).trans (hl J hj).2.1)
    rw [sameCross,ih hl hs₁,h₁,allpairs_cons,common_rev hi.2.1,h₂,
      List.sum_map_zero,zero_add,add_zero]

theorem CP_eq (h : Good L) (hs : Sorted L) :
    CP L=(L.map Fees.diagonal).sum+allpairs L common := by
  rw [CP,sameCross_eq h hs,List.map_congr_left
    (f:=diag) (g:=Fees.diagonal) (fun I hi => diag_eq (h I hi))]

theorem piece_eval (h : Proper I) :
    Evaluates (volume.restrict (Ioi (0:ℝ))) (fun z => oneAt I z / z^2) (Fees.mass I) := by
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
    window,cut_contact h.left h.right,max_eq_right (sub_nonneg.mpr h.2.1.le)]
  rfl

theorem R_eval (h : Good L) :
    Evaluates (volume.restrict (Ioi (0:ℝ))) (fun z => orderAt L z / z^2)
      (L.map Fees.mass).sum := by
  have hev := list_integral (fun I z => oneAt I z / z^2) Fees.mass
    (L:=L) (fun I hi => piece_eval (h I hi))
  simpa only [orderAt,div_eq_mul_inv,List.sum_map_mul_right] using hev

theorem R_eq (h : Good L) : R L = (L.map Fees.mass).sum := (R_eval h).2

theorem exact_eq (h : Good L) (hs : Sorted L) : exactCost L=fee L := by
  rw [exactCost,CP_eq h hs,upper_eq h,charges_eq h,R_eq h]
  change _ = ((L.map Fees.diagonal).sum + allpairs L cross)/(2*(L.map Fees.mass).sum)
  unfold cross
  simp only [allpairs_add,allpairs_mul]
  ring

end FC.FeeBridge
#print axioms FC.FeeBridge.R_eq
#print axioms FC.FeeBridge.exact_eq
