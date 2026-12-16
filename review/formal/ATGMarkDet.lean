import ATGMarkLine
import ATGGlobalChart
import NumberFieldFiniteScale

/-! Product formula for the determinant against a rational flag.
The local quantity here already includes n_v, so no second degree
factor occurs in the sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral NumberField
variable {K : Type} [Field K] {a b : ℤ × ℤ} {X Y : K}

def detAt (a : ℤ × ℤ) (X Y : K) := (a.1:K)*Y-a.2*X

theorem val_det_le (v : Val K) (a : ℤ × ℤ) (X Y : K) :
    min (v X) (v Y) ≤ v (detAt a X Y) := by
  apply v.map_le_sub
  · rw [v.map_mul]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left
      (by simpa only [Ge,WithTop.coe_zero] using (reg_int v a.1).ge))
  · rw [v.map_mul]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left
      (by simpa only [Ge,WithTop.coe_zero] using (reg_int v a.2).ge))

theorem Basis.primitive (h : Basis a b) (v : Val K) :
    min (v (a.1:K)) (v (a.2:K))=0 := by
  have he := val_det_le v b (a.1:K) a.2
  have hd : detAt b (a.1:K) a.2= -↑(cross a b) := by
    simp only [detAt,cross,Int.cast_sub,Int.cast_mul]
    ring
  apply le_antisymm
  · rw [hd,v.map_neg] at he
    rcases h with h|h <;> simpa only [h,Int.cast_neg,Int.cast_one,v.map_neg,v.map_one] using he
  exact le_min (by simpa only [Ge,WithTop.coe_zero] using (reg_int v a.1).ge)
    (by simpa only [Ge,WithTop.coe_zero] using (reg_int v a.2).ge)

theorem Basis.det_chart (h : Basis a b) (v : Val K) {y t : K} (hy : Ge v y 0)
    (hx : X=t*(a.1+y*b.1)) (hz : Y=t*(a.2+y*b.2)) :
    min (v X) (v Y)=v t ∧ v (detAt a X Y)=v t+v y := by
  have hd : detAt b X Y= -t*↑(cross a b) := by
    simp only [detAt,cross,hx,hz,Int.cast_sub,Int.cast_mul]
    ring
  have he : detAt a X Y= t*y*↑(cross a b) := by
    simp only [detAt,cross,hx,hz,Int.cast_sub,Int.cast_mul]
    ring
  have hh := val_det_le v b X Y
  rw [hd] at hh
  constructor
  · apply le_antisymm
    · rcases h with h|h <;>
        simpa only [h,Int.cast_neg,Int.cast_one,mul_neg_one,mul_one,v.map_neg] using hh
    have ht (i j : ℤ) : v t≤v (t*((i:K)+y*j)) := by
      rw [v.map_mul]
      have hv := (reg_int v i).ge.add ((hy.mul (reg_int v j).ge).down (by simp))
      exact le_add_of_nonneg_right (by simpa only [Ge,WithTop.coe_zero] using hv)
    rw [hx,hz]
    exact le_min (ht _ _) (ht _ _)
  rw [he]
  rcases h with h|h <;> simp only [h,Int.cast_neg,Int.cast_one,mul_neg_one,mul_one,v.map_neg,v.map_mul]

variable [NumberField K]

theorem Basis.det_ne (h : Basis a b) (hn : nonrational X Y) : detAt a X Y≠0 := by
  intro he
  let φ := Arch.emb K 0
  apply hn φ
  refine ⟨a.1,a.2,h.ne.imp (by exact_mod_cast fun h : a.1≠0 => h)
    (by exact_mod_cast fun h : a.2≠0 => h),?_⟩
  simpa only [map_mul,map_intCast,Rat.cast_intCast] using
    congrArg φ (sub_eq_zero.mp he)

theorem Basis.height (h : Basis a b) (g : Metric) :
    projective g (a.1:K) (a.2:K)=line g a :=
  flag_height g a (fun v _ _ => h.primitive v)

def slack (a : ℤ × ℤ) (X Y : K) (v : Site K) :=
  (Real.log (max (Finite.allPlaces K v X) (Finite.allPlaces K v Y)) -
    Real.log (Finite.allPlaces K v (detAt a X Y)))/(Module.finrank ℚ K:ℝ)

theorem slack_formula (a : ℤ × ℤ) (X Y : K) (v : Site K) :
    slack a X Y v = mass v*((val v (detAt a X Y)).untop₀ -
      (min (val v X) (val v Y)).untop₀)*lg (rational v) := by
  rw [mul_sub,sub_mul]
  have h₁ := Finite.log_value K v.1 v.2 (detAt a X Y)
  have h₂ := Finite.log_pair K v.1 v.2 X Y
  unfold slack mass val rational
  change (Real.log (max (Finite.abv K v.1 v.2 X) (Finite.abv K v.1 v.2 Y)) -
    Real.log (Finite.abv K v.1 v.2 (detAt a X Y))) / _=_
  unfold Gauss.ord at h₁
  rw [h₂,h₁]
  ring

theorem Basis.nonneg (h : Basis a b) (hn : nonrational X Y) (v : Site K) :
    0≤slack a X Y v := by
  rw [slack_formula]
  have hd := val_det_le (val v) a X Y
  obtain ⟨m,hm⟩ := Jet.finite (val v) (h.det_ne hn)
  have he : val v (detAt a X Y)=↑m := hm
  rw [he] at hd ⊢
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top
    (WithTop.coe_ne_top (a:=m)) hd)
  rw [←hu,WithTop.coe_le_coe] at hd
  rw [←hu,WithTop.untop₀_coe,WithTop.untop₀_coe]
  exact mul_nonneg (mul_nonneg (Finite.nonneg K _ _) (sub_nonneg.mpr hd))
    (Real.log_nonneg (by exact_mod_cast v.1.prop.one_lt.le))

theorem Data.slack_chart (d : Data X Y) (hn : nonrational X Y) (v : Site K)
    (h : Basis a b) (he : cross a (d.a v)=0) :
    ∃ c : ℝ, Eqv (val v) (d.y v) c ∧ slack a X Y v=mass v*c*lg (rational v) := by
  obtain ⟨t,ht,hx,hz⟩ := d.chart v
  have hv : Basis (d.a v) (d.b v) := d.det v
  obtain ⟨hm,hd⟩ := hv.det_chart (val v) (d.unit v) hx hz
  have hy : d.y v≠0 := by
    intro hy
    apply hv.det_ne hn
    simp only [detAt,hx,hz,hy,zero_mul,add_zero]
    ring
  obtain ⟨c,hc⟩ := Jet.finite (val v) hy
  obtain ⟨u,hu⟩ := Jet.finite (val v) ht
  have ha : val v (detAt a X Y)=val v (detAt (d.a v) X Y) := by
    rcases h.sign hv he with hs|hs
    · rw [hs]
    have he' : detAt (d.a v) X Y= -detAt a X Y := by simp [hs,detAt];ring
    rw [he',(val v).map_neg]
  refine ⟨c,hc,?_⟩
  rw [slack_formula,ha,hd,hm,show val v t=↑u from hu,show val v (d.y v)=↑c from hc,
    ←WithTop.coe_add,WithTop.untop₀_coe,WithTop.untop₀_coe,add_sub_cancel_left]

theorem slack_summable (a : ℤ × ℤ) (X Y : K) : Summable (slack a X Y) := by
  have hX : Summable (fun v : FinitePlace K => Real.log (max (v X) (v Y))) :=
    summable_of_hasFiniteSupport (Finite.pair_finite K X Y)
  have hD : Summable (fun v : FinitePlace K => Real.log (v (detAt a X Y))) :=
    summable_of_hasFiniteSupport (Finite.log_finite K (detAt a X Y))
  exact ((Finite.allPlaces K).summable_iff.mpr (hX.sub hD)).div_const _

theorem Basis.slack_le (h : Basis a b) (hn : nonrational X Y) (g : Metric) :
    (∑' v,slack a X Y v) ≤ line g a + projective g X Y := by
  have hd := h.det_ne hn
  have hX : Summable (fun v : FinitePlace K => Real.log (max (v X) (v Y))) :=
    summable_of_hasFiniteSupport (Finite.pair_finite K X Y)
  have hD : Summable (fun v : FinitePlace K => Real.log (v (detAt a X Y))) :=
    summable_of_hasFiniteSupport (Finite.log_finite K (detAt a X Y))
  have hh (φ : K →+* ℂ) :
      Real.log ‖φ (detAt a X Y)‖ ≤ line g a + Real.log ‖applied g (φ X) (φ Y)‖ := by
    have hc := (map_ne_zero φ).mpr hd
    simp only [detAt,map_sub,map_mul,map_intCast] at hc ⊢
    exact log_wedge g hc
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun φ _ => hh φ)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,NumberField.Embeddings.card,
    nsmul_eq_mul] at hs
  have hS : (∑' v,slack a X Y v) =
      ((∑' w : FinitePlace K,Real.log (max (w X) (w Y))) -
        (∑' w : FinitePlace K,Real.log (w (detAt a X Y))))/(Module.finrank ℚ K:ℝ) := by
    unfold slack
    rw [tsum_div_const,←hX.tsum_sub hD]
    have e := (Finite.allPlaces K).tsum_eq (fun w : FinitePlace K =>
      Real.log (max (w X) (w Y)) - Real.log (w (detAt a X Y)))
    exact congrArg (fun t : ℝ => t / (Module.finrank ℚ K:ℝ)) e
  have hp : 0<(Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  rw [hS,projective,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hs,Finite.product_formula hd]

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.Basis.nonneg
#print axioms FC.Fibre.ATG.H.Data.slack_chart
#print axioms FC.Fibre.ATG.H.Basis.slack_le
