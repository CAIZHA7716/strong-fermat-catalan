import ATGGlobalPlaces
import ATGGlobalHeight
import ATGGlobalIntegrals

/-! Pass from the legal coordinates in ATGFrame to actual unimodular
integer flags and finitely supported logarithmic weights on E. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral Gain FeeBridge

variable {K : Type} [Field K] [NumberField K] {X Y : K} {g : Metric} {P : Profile}
  {y : ℕ → ℕ → K} {u S : ℕ → ℕ → ℝ}

structure Data (X Y : K) where
  a : Site K → ℤ × ℤ
  b : Site K → ℤ × ℤ
  y : Site K → K
  w : Site K → ℝ
  det : ∀ v, (a v).1*(b v).2-(a v).2*(b v).1=1 ∨ (a v).1*(b v).2-(a v).2*(b v).1= -1
  chart : ∀ v, ∃ c : K, c≠0 ∧ X=c*((a v).1+y v*(b v).1) ∧ Y=c*((a v).2+y v*(b v).2)
  unit : ∀ v, Ge (val v) (y v) 0
  nonneg : ∀ v, 0≤w v
  support : Function.HasFiniteSupport w

namespace Data
variable (d : Data X Y)

def localGain (T : Atlas K) (P : Profile) (v : Site K) :=
  gain P (T (rational v) (label v) (d.y v)) (d.w v)

def cost (g : Metric) (P : Profile) (v : Site K) :=
  d.w v * max (projective g ((d.a v).1:K) ((d.a v).2:K)) (-Choice.massB P/2)

def fits (g : Metric) (P : Profile) (y : ℕ → ℕ → K) (u S : ℕ → ℕ → ℝ) :=
  ∀ v, d.y v=pull y v ∧ d.w v=pull u v*lg (rational v) ∧
    d.cost g P v=pull S v*pull u v*lg (rational v)

theorem finite_cost (g : Metric) (P : Profile) :
    Function.HasFiniteSupport (fun v => mass v*d.cost g P v) := by
  apply d.support.subset
  intro v hv
  change mass v*d.cost g P v≠0 at hv
  change d.w v≠0
  exact fun e => hv (by simp [cost,e])

end Data

theorem chooseData (h : admissible g P X Y y u S) :
    ∃ d : Data X Y, d.fits g P y u S := by
  obtain ⟨s,hs⟩ := h
  have all (v : Site K) := hs (rational v) v.1.prop (label v) (label_mem v)
  choose a b hd hc hp he using fun v => (all v).2.2.2
  let d : Data X Y := {
    a := a
    b := b
    y := pull y
    w := fun v => pull u v*lg (rational v)
    det := hd
    chart := hc
    unit := fun v => by rw [←label_val];exact (all v).1
    nonneg := fun v => mul_nonneg (all v).2.1 (Real.log_nonneg (by
      exact_mod_cast (show 1≤rational v from v.1.prop.one_lt.le)))
    support := finite _ s (fun v ho => mul_eq_zero_of_left ((all v).2.2.1 ho) _)
  }
  refine ⟨d,fun v => ⟨rfl,rfl,?_⟩⟩
  change pull u v*lg (rational v) *
    max (projective g ((a v).1:K) ((a v).2:K)) (-Choice.massB P/2)=_
  rw [flag_height g (a v) (hp v)]
  have hh : max (line g (a v)) (-Choice.massB P/2)*pull u v=pull S v*pull u v := he v
  rw [←hh]
  ring

theorem account (T : Atlas K) (d : Data X Y) (h : d.fits g P y u S) (v : Site K) :
    mass v*d.localGain T P v - mass v*d.cost g P v =
      mass v*pull (fun q l => value T P q l (y q l) (u q l) (S q l) -
        oneCharge (rev P) q/2) v := by
  obtain ⟨hy,hw,hc⟩ := h v
  rw [Data.localGain,hy,hw,hc,gain_eq P _ (show Nat.Prime (rational v) from v.1.prop)]
  unfold pull value
  ring

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.Data.finite_cost
#print axioms FC.Fibre.ATG.H.chooseData
#print axioms FC.Fibre.ATG.H.account
