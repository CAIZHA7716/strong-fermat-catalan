import ATGMarkCoords

/-! The local volume of the actual Witt-vector symmetric block at a number-field site, computed before extension of coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Local FeeBridge

variable {K : Type} [Field K] [NumberField K] {X Y : K}
    {N n : ℕ} {P : Gain.Profile}

def siteRing (v : Site K) := Cp.rings K (rational v) v.1.prop (label v) (label_mem v)
theorem siteRoot (v : Site K) : Rooted (siteRing v).p := by
  let _ : Fact (rational v).Prime := ⟨v.1.prop⟩
  exact cp_rooted (rational v)

def siteSymbol (d : Data X Y) (v : Site K) :=
  algebraic (siteRing v) v.1.prop (coords_ne d v) (d.y v)

theorem siteVal (d : Data X Y) (v : Site K) :
    Eqv (siteRing v).v (((siteRing v).firstOrder v.1.prop).res (siteSymbol d v).c)
      (scaleAt X Y v) := by
  dsimp only [siteSymbol,algebraic,Eqv]
  rw [Thick.res_algebraic,(siteRing v).compatible]
  exact coords_val d v

def siteVolume (d : Data X Y) (v : Site K) (N n : ℕ) (P : Gain.Profile) :=
  (siteSymbol d v).average ((siteRing v).normalized v.1.prop) v.1.prop
    (siteRing v).bij (siteRoot v) N n P (d.w v)

theorem siteVolume_eq (d : Data X Y) (v : Site K) (hs : FC.Positive.Supported P)
    (hN : 4≤N) (hn : Even n) :
    siteVolume d v N n P=block (rational v) N n P
      (Cp.atlas K (rational v) (label v) (d.y v)) (scaleAt X Y v) (d.w v) := by
  have hy : Ge (Spectral.Finite.val K (rational v) (label v)) (d.y v) 0 := by
    rw [label_val];exact d.unit v
  exact Symbol.average_eq _ _ _ (siteVal d v) hs (d.nonneg v) hN hn
    (r:=((siteRing v).model v.1.prop).chart (d.y v) hy)
    ((siteRing v).expansion v.1.prop hy)
    ((Cp.actual K (rational v) v.1.prop (label v) (label_mem v) _ hy).represents hy)

theorem site_weighted (d : Data X Y) (v : Site K) (hs : FC.Positive.Supported P)
    (hN : 4≤N) (hn : Even n) :
    mass v*siteVolume d v N n P=
      Sym.J n*(mass v*d.localGain (Cp.atlas K) P v + adjust X Y v*R (rev P))+
      Sym.rank n*n^2*traceContact N v := by
  rw [siteVolume_eq d v hs hN hn]
  unfold block Data.localGain scaleAt adjust traceContact
  ring

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.siteVolume_eq
#print axioms FC.Fibre.ATG.H.Power.site_weighted
