import ATGMarkStable
import ATGMarkAxisValue
import ATGLocalConcrete

/-! H, Theorem E with one fixed mark, the permitted positive
reflection sign, and the original half-mass condition. No
unrestricted-weight comparison is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG
open Jet Spectral FeeBridge
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X Y : K} {P : Gain.Profile}
  {T : Atlas K} {rings : Local.PlaceRings K}

namespace H

theorem axis_stable (K : Type) [Field K] [NumberField K] (hs : Positive.Supported P) :
    (axis K hs).Stable P := by
  intro U V h
  have ht : (∑' v,(axis K hs).stake v)=R (rev P) := (axis_weight K hs).tsum_eq
  by_cases he : V=0
  · subst V
    have hu := h.resolve_right (not_not.mpr rfl)
    have ho (v : Site K) : (axis K hs).onLine U 0 v=(axis K hs).stake v := by
      rw [Data.onLine,ite_eq_left (by simp [axis,detAt])]
    have hm (σ : Gal(K/ℚ)) : markShare P (0:K) 1 U 0 σ=0 := by simp [markShare,hu.symm]
    simp_rw [ho,hm]
    rw [ht,Finset.sum_const_zero]
    linarith
  have ho (v : Site K) : (axis K hs).onLine U V v=0 := by
    rw [Data.onLine,ite_eq_right (by simp [axis,detAt,he])]
  have hm (σ : Gal(K/ℚ)) : markShare P (0:K) 1 U V σ ≤
      R (rev P)/(Fintype.card Gal(K/ℚ):ℝ) := by
    unfold markShare
    split
    · exact le_rfl
    exact div_nonneg (total_pos hs).le (by positivity)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun σ _ => hm σ)
  rw [shares_total K P] at hh
  simp_rw [ho]
  rw [tsum_zero,ht]
  linarith only [hh]

theorem axis_projective (K : Type) [Field K] [NumberField K] :
    projective .euclid (0:K) 1=0 := by
  have h : Basis (0,1) (1,0) := Or.inr (by norm_num [cross])
  simpa [line,metricLog] using h.height (K:=K) .euclid

def balance (g : Metric) (d : Data X Y) (T : Atlas K) (P : Gain.Profile) (v : Site K) :=
  mass v*(d.localGain T P v-d.w v*line g (d.a v))

theorem Data.fee_summable (d : Data X Y) (g : Metric) :
    Summable (fun v => mass v*(d.w v * line g (d.a v))) := by
  apply summable_of_hasFiniteSupport
  apply d.support.subset
  intro v hv
  exact fun h => hv (by simp [show d.w v=0 from h])

theorem Data.capped (d : Data X Y) (ha : rings.Actual T) (hs : Positive.Supported P)
    (hn : nonrational X Y) (g : Metric) :
    (∑' v,mass v*d.localGain T P v)-(∑' v,mass v*d.cost g P v) ≤
      ∑' v,balance g d T P v := by
  have hG := d.gain_sum ha hs hn
  have hC := d.cost_sum g P
  have hf := d.fee_summable g
  rw [←hG.tsum_sub hC]
  unfold balance
  simp_rw [mul_sub]
  apply (hG.sub hC).tsum_le_tsum _ (hG.sub hf)
  intro v
  have hv : Basis (d.a v) (d.b v) := d.det v
  apply sub_le_sub_left
  rw [Data.cost,hv.height]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (d.nonneg v))
    (Finite.nonneg K _ _)

end H

def StableMark (T : Atlas K) :=
  ∀ P, Positive.Supported P → ∀ (g : Metric) (X Y : K), X≠0 ∨ Y≠0 →
    ∀ d : H.Data X Y, d.Stable P → (∑' v,H.balance g d T P v) ≤
      H.mark P (H.projective g X Y) + (CP (rev P)+H.opposite P)/2

open H

theorem StableMark.scalar (h : StableMark T) (ha : rings.Actual T) (hs : Positive.Supported P) :
    charges (rev P)-Choice.massB P*R (rev P) ≤ CP (rev P)+H.opposite P := by
  have hh := h P hs .euclid 0 1 (Or.inr one_ne_zero) (axis K hs) (axis_stable K hs)
  have he (v : Site K) : balance .euclid (axis K hs) T P v =
      mass v*(axis K hs).localGain T P v := by
    rw [balance,show line .euclid ((axis K hs).a v)=0 by simp [line,metricLog,axis],
      mul_zero,sub_zero]
  simp_rw [he] at hh
  rw [(axis_total ha hs).tsum_eq,axis_projective,mark_eq,mul_zero,zero_add] at hh
  linarith

theorem StableMark.single [IsGalois ℚ K] (h : StableMark T) (ha : rings.Actual T) :
    SingleMark T := by
  intro P hs g X Y hn d
  apply sub_le_iff_le_add.mp
  by_cases hb : d.balanced P
  · exact (d.capped ha hs hn g).trans (h P hs g X Y (Or.inl (nonzero hn)) d (d.stable hs hn hb))
  exact (d.unbalanced ha hs hn g hb).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (h.scalar ha hs) (by norm_num)))

theorem StableMark.canonical [IsGalois ℚ K] (h : StableMark (Local.Cp.atlas K)) :
    SingleMark (Local.Cp.atlas K) := h.single (Local.Cp.actual K)

end FC.Fibre.ATG
#print axioms FC.Fibre.ATG.StableMark.scalar
#print axioms FC.Fibre.ATG.StableMark.single
#print axioms FC.Fibre.ATG.StableMark.canonical
