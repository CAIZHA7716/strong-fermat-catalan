import ATGGlobalProfile
import ATGLocalPresentation

/-! At zero weight the least valuation of every occupied layer at
slot zero is zero when the chart's first coefficient is integral.
The upper bounds use the actual columns (1,0) and (ξ,0). -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Local FC.Positive MeasureTheory Set

variable {A E : Type} [CommRing A] [Field E] {q j : ℕ} {v : Val E}
    {p : Local.Period A q v} {r : Local.Chart p} {M : Pattern}
    {t : Template q} {P : Gain.Profile}

theorem zero_value (r : Local.Chart p) (M : Pattern) (j : ℕ) :
    (0:ℝ)∈r.values M 0 j 0 0 := by
  by_cases hj : j=0
  · refine ⟨1,0,by simp [p.shift0],dvd_zero _,?_,?_⟩
    · intro i hi;omega
    · simp only [Local.Chart.layer,hj,ite_true,Local.Chart.row,p.fr_zero,mul_zero,
        add_zero,map_one,min_self,Rat.cast_zero,mul_zero,sub_zero]
      exact val_one _
  refine ⟨p.ξ,0,by simp [p.shift0],dvd_zero _,?_,?_⟩
  · intro i hi;omega
  · simp only [Local.Chart.layer,hj,ite_false,Local.Chart.row,p.fr_zero,mul_zero,
      add_zero,min_self,Rat.cast_zero,mul_zero,sub_zero]
    refine ⟨1,by simp,?_⟩
    rw [Local.Chart.linear,p.fr_zero,map_one,map_zero,mul_zero,add_zero]
    exact val_one _

theorem least_zero (hd : Ge v r.D 0) (h : r.Represents t)
    (hm : M∈patterns) (hj : j<arity M 0) : t.pivot M 0 j 0 0=0 := by
  have h₀ := h M hm 0 (by decide) j hj 0 0
  refine le_antisymm (h₀.2 (zero_value r M j)) ?_
  obtain ⟨a,b,_,_,_,hl⟩ := h₀.1
  simp only [Local.Chart.layer,min_self,Rat.cast_zero,mul_zero,sub_zero] at hl
  split at hl
  · exact WithTop.coe_le_coe.mp ((p.integral _).trans_eq hl)
  obtain ⟨c,_,hc⟩ := hl
  have hg : Ge v (r.linear 0 c b) 0 :=
    (p.integral c).add ((hd.mul (p.integral _)).down (by norm_num))
  exact WithTop.coe_le_coe.mp (hg.trans_eq hc)

theorem zero_layer (hs : Positive.Supported P) (hd : Ge v r.D 0)
    (h : r.Represents t) (z : ℝ) : (t.column P).layers z 0 0=0 := by
  unfold Column.layers
  apply Finset.sum_eq_zero
  intro j hj
  have he : j<arity (pattern P q z) 0 := by
    rw [arity_eq P q z (by decide : 0≤(2:ℕ))]
    exact Finset.mem_range.mp hj
  have hr := t.rat P z 0 j 0
  rw [Rat.cast_zero,Template.shift,ite_eq_left ⟨by decide,he⟩] at hr
  rw [hr,balanced,zero_div,neg_zero]
  exact least_zero hd h (pattern_mem hs.sorted _ _) he

theorem idle (hs : Positive.Supported P) (hd : Ge v r.D 0)
    (h : r.Represents t) (hq : q.Prime) (h₅ : 5≤q) : gain P t 0=0 := by
  have hp : (5:ℝ)≤q := by exact_mod_cast h₅
  have hz (z : ℝ) (hu : z∈Ico (1:ℝ) q) : layers P t 0 z=0 := by
    have he : layers P t 0 z=lg q*(t.column P).value 0 z := by
      simpa only [zero_mul] using layers_eq P t hq 0 z
    rw [he,Positive.Column.value_eq _ hs (by linarith) hu,zero_mul,zero_layer hs hd h]
    have h₁ := Positive.outside hs (z:=(q:ℝ)^1*z) (Or.inr (by
      rw [pow_one];exact hp.trans (le_mul_of_one_le_right (by positivity) hu.1)))
    have h₂ := Positive.outside hs (z:=(q:ℝ)^2*z) (Or.inr (by
      exact (show (5:ℝ)≤(q:ℝ)^2 by nlinarith).trans
        (le_mul_of_one_le_right (by positivity) hu.1)))
    simp only [Column.layers,h₁,h₂,Finset.range_zero,Finset.sum_empty,zero_div,add_zero,mul_zero]
  have h₀ : D₀ P t 0=0 := by
    unfold D₀
    rw [setIntegral_congr_fun measurableSet_Ico
      (show EqOn (fun z => layers P t 0 z/z^2) (fun _ => 0) (Ico (1:ℝ) q) by
        intro z hu
        simp only [hz z hu,zero_div])]
    simp
  rw [gain,h₀,C₀_eq,FeeBridge.oneCharge_zero (supported hs).good h₅]
  norm_num

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.least_zero
#print axioms FC.Fibre.ATG.H.idle
