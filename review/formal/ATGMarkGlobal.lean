import ATGMarkBound
import ATGMarkDet

/-! A single inequality handles both types of places. Put
Z=max(h(α),-B/2). Each flag contributes at least ±Z times its
weighted mass, according as it is on or off the tested line. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral FeeBridge
variable {K : Type} [Field K] [NumberField K] {X Y : K} {a b : ℤ × ℤ}
  {T : Atlas K} {rings : Local.PlaceRings K} {P : Gain.Profile}

def contact (P : Gain.Profile) (v : Site K) := mass v*oneCharge (rev P) (rational v)

theorem contact_sum (K : Type) [Field K] [NumberField K] (hs : Positive.Supported P) :
    HasSum (contact (K:=K) P) (charges (rev P)) := by
  have hf : Function.HasFiniteSupport (contact (K:=K) P) := by
    apply finite _ (Finset.range 5)
    intro v hv
    rw [contact,oneCharge_zero (supported hs).good
      (le_of_not_gt (fun h => hv (Finset.mem_range.mpr h))),mul_zero]
  have hh := collect_sum (show Summable _ from summable_of_hasFiniteSupport hf)
  have he : collect (contact (K:=K) P) =
      fun q : ℕ => if q.Prime then oneCharge (rev P) q else 0 := by
    funext q
    by_cases h : q.Prime
    · rw [collect,dite_eq_left h,ite_eq_left h]
      change (∑ z : Finite.Over K ⟨q,h⟩, Finite.mass K ⟨q,h⟩ z*oneCharge (rev P) q) = _
      rw [←Finset.sum_mul]
      exact (congrArg (fun t : ℝ => t * oneCharge (rev P) q)
        (Finite.sum_mass K ⟨q,h⟩)).trans (one_mul _)
    rw [collect,dite_eq_right h,ite_eq_right h]
  rw [he] at hh
  change HasSum (contact (K:=K) P) (∑' q : ℕ,if q.Prime then oneCharge (rev P) q else 0)
  rw [hh.tsum_eq]
  exact (summable_of_hasFiniteSupport hf).hasSum

theorem total_pos (hs : Positive.Supported P) : 0<R (rev P) := by
  rw [(costs hs).1]
  exact hs.mass_pos

def cap (P : Gain.Profile) (g : Metric) (a : ℤ × ℤ) :=
  max (line g a) (-Choice.massB P/2)

namespace Data
variable (d : Data X Y)

def signed (a : ℤ × ℤ) (v : Site K) :=
  if cross a (d.a v)=0 then mass v*d.w v else -(mass v*d.w v)

def balanced (P : Gain.Profile) : Prop :=
  ∀ v : Site K, (∑' u,d.signed (d.a v) u) ≤ R (rev P)

theorem signed_sum (a : ℤ × ℤ) : Summable (d.signed a) := by
  apply summable_of_hasFiniteSupport
  apply d.support.subset
  intro v hv
  exact fun h => hv (by simp [signed,show d.w v=0 from h])

theorem signed_cost (h : Basis a b) (g : Metric) (P : Gain.Profile) (v : Site K) :
    d.signed a v*cap P g a ≤ mass v*d.cost g P v := by
  have hv : Basis (d.a v) (d.b v) := d.det v
  have hp : 0≤mass v*d.w v := mul_nonneg (Finite.nonneg K _ _) (d.nonneg v)
  rw [signed,cost,hv.height,←mul_assoc]
  split
  · next he =>
    rcases h.sign hv he with hh|hh
    · rw [hh,cap]
    rw [hh,line_neg,cap]
  next he =>
    rw [neg_mul,←mul_neg]
    apply mul_le_mul_of_nonneg_left _ hp
    exact (neg_le_neg (le_max_left _ _)).trans ((line_pair g he).trans (le_max_left _ _))

theorem signed_local (ha : rings.Actual T) (hs : Positive.Supported P) (hn : nonrational X Y)
    (h : Basis a b) (g : Metric) (v : Site K) :
    mass v*d.localGain T P v - mass v*d.cost g P v ≤
      contact P v/2 + slack a X Y v*R (rev P) -
        d.signed a v*(Choice.massB P/2 + cap P g a) := by
  have hc := d.signed_cost h g P v
  have hp : 0≤mass v := Finite.nonneg K _ _
  by_cases he : cross a (d.a v)=0
  · obtain ⟨c,hy,hv⟩ := d.slack_chart hn v h he
    have hl := mul_le_mul_of_nonneg_left (d.local_other ha hs v hy) hp
    rw [hv,contact,signed,ite_eq_left he]
    rw [signed,ite_eq_left he] at hc
    linarith only [hc,hl]
  have hl := mul_le_mul_of_nonneg_left (d.local_unit ha hs v) hp
  have hd := mul_nonneg (h.nonneg hn v) (total_pos hs).le
  rw [contact,signed,ite_eq_right he]
  rw [signed,ite_eq_right he] at hc
  linarith only [hc,hl,hd]

theorem gain_sum (ha : rings.Actual T) (hs : Positive.Supported P) (hn : nonrational X Y) :
    Summable (fun v => mass v*d.localGain T P v) :=
  summable_of_hasFiniteSupport ((d.finite_gain ha.presented hs hn).mul_right mass)

theorem cost_sum (g : Metric) (P : Gain.Profile) :
    Summable (fun v => mass v*d.cost g P v) :=
  summable_of_hasFiniteSupport (d.finite_cost g P)

theorem signed_global (ha : rings.Actual T) (hs : Positive.Supported P) (hn : nonrational X Y)
    (h : Basis a b) (g : Metric) :
    (∑' v,mass v*d.localGain T P v) - (∑' v,mass v*d.cost g P v) ≤
      charges (rev P)/2 + (∑' v,slack a X Y v)*R (rev P) -
        (∑' v,d.signed a v)*(Choice.massB P/2+cap P g a) := by
  have hG := d.gain_sum ha hs hn
  have hC := d.cost_sum g P
  have h₀ := (contact_sum K hs).summable.div_const 2
  have h₁ := (slack_summable a X Y).mul_right (R (rev P))
  have h₂ := (d.signed_sum a).mul_right (Choice.massB P/2+cap P g a)
  have hh := (hG.sub hC).tsum_le_tsum (d.signed_local ha hs hn h g) ((h₀.add h₁).sub h₂)
  rw [hG.tsum_sub hC,(h₀.add h₁).tsum_sub h₂,h₀.tsum_add h₁,
    tsum_div_const,(contact_sum K hs).tsum_eq,tsum_mul_right,tsum_mul_right] at hh
  exact hh

theorem unbalanced (ha : rings.Actual T) (hs : Positive.Supported P) (hn : nonrational X Y)
    (g : Metric) (hu : ¬d.balanced P) :
    (∑' v,mass v*d.localGain T P v) - (∑' v,mass v*d.cost g P v) ≤
      mark P (projective g X Y)+(charges (rev P)-Choice.massB P*R (rev P))/2 := by
  obtain ⟨v,hv⟩ := not_forall.mp hu
  have h : Basis (d.a v) (d.b v) := d.det v
  have hp : 0≤Choice.massB P/2+cap P g (d.a v) := by
    unfold cap
    linarith only [le_max_right (line g (d.a v)) (-Choice.massB P/2)]
  have h₁ := mul_le_mul_of_nonneg_right (le_of_not_ge hv) hp
  have h₂ := mul_le_mul_of_nonneg_right (h.slack_le hn g) (total_pos hs).le
  have h₃ := mul_le_mul_of_nonneg_right
    (show line g (d.a v) ≤ cap P g (d.a v) from le_max_left _ _) (total_pos hs).le
  rw [mark_eq]
  linarith only [h₁,h₂,h₃,d.signed_global ha hs hn h g]

end Data
end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.contact_sum
#print axioms FC.Fibre.ATG.H.Data.unbalanced
