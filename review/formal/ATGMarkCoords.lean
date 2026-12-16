import ATGMarkDensity
import ATGMarkTables
import ATGLocalConcrete

/-! The change to a primitive chart scales all leading residuals by the content of the original pair. This includes charts with X or Y zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Local

variable {K : Type} [Field K] [NumberField K] {X Y : K}
    {q N n l : ℕ} {P : Gain.Profile}

def coords (d : Data X Y) (v : Site K) := Classical.choose (d.chart v)

theorem coords_ne (d : Data X Y) (v : Site K) : coords d v≠0 :=
  (Classical.choose_spec (d.chart v)).1

theorem coord_min (d : Data X Y) (v : Site K) :
    val v (coords d v)=min (val v X) (val v Y) := by
  let c := coords d v
  let ν := val v
  let a := d.a v
  let b := d.b v
  let y := d.y v
  have hx : X=c*((a.1:K)+y*b.1) := (Classical.choose_spec (d.chart v)).2.1
  have hy : Y=c*((a.2:K)+y*b.2) := (Classical.choose_spec (d.chart v)).2.2
  have hi (x : ℤ) := (H.reg_int ν x).ge
  have hm (x y : ℤ) : 0≤ν ((x:K)+(d.y v)*y) := by
    rw [←WithTop.coe_zero]
    exact (hi x).add (((d.unit v).mul (hi y)).down (by simp))
  have he : X*b.2-Y*b.1=c*↑(a.1*b.2-a.2*b.1) := by
    rw [hx,hy,Int.cast_sub,Int.cast_mul,Int.cast_mul]
    ring
  have hν : ν (X*b.2-Y*b.1)=ν c := by
    rcases (show a.1*b.2-a.2*b.1=1 ∨ a.1*b.2-a.2*b.1= -1 from d.det v) with h|h
    · rw [he,h,Int.cast_one,mul_one]
    rw [he,h,Int.cast_neg,Int.cast_one,mul_neg_one,ν.map_neg]
  change ν c=min (ν X) (ν Y)
  apply le_antisymm
  · rw [hx,hy,ν.map_mul,ν.map_mul]
    exact le_min (le_add_of_nonneg_right (hm _ _)) (le_add_of_nonneg_right (hm _ _))
  rw [←hν]
  apply ν.map_le_sub
  · rw [ν.map_mul]
    exact (min_le_left _ _).trans <| le_add_of_nonneg_right
      (by simpa only [Ge,WithTop.coe_zero] using hi b.2)
  rw [ν.map_mul]
  exact (min_le_right _ _).trans <| le_add_of_nonneg_right
    (by simpa only [Ge,WithTop.coe_zero] using hi b.1)

def scaleAt (X Y : K) (v : Site K) := (min (val v X) (val v Y)).untop₀

theorem coords_val (d : Data X Y) (v : Site K) :
    Eqv (Spectral.Finite.val K (rational v) (label v)) (coords d v) (scaleAt X Y v) := by
  obtain ⟨c,hc⟩ := Jet.finite (val v) (coords_ne d v)
  rw [Eqv,label_val,scaleAt,←coord_min d v,show val v (coords d v)=↑c from hc]
  simp

def algebraic (b : PlaceRing K q l) (hq : q.Prime) {c : K} (hc : c≠0) (y : K) :
    Symbol (b.firstOrder hq) where
  c := (b.firstOrder hq).algebraic b.φ c
  y := (b.firstOrder hq).algebraic b.φ y
  unit := by rw [Thick.res_algebraic];exact (map_ne_zero b.φ).mpr hc

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.coord_min
#print axioms FC.Fibre.ATG.H.Power.coords_val
