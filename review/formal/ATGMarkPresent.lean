import ATGMarkConcrete

/-! The coefficient field and its absolute discriminant now determine the matrices and parameter changes. The input does not include any local volume identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet

variable {K : Type} [Field K] [NumberField K] {X Y : K}
    {N n : ℕ} {P : Gain.Profile} {G : Grid P N}

structure Presentation (F : Packet G n) (g : Metric) (d : Data X Y) where
  L : Type
  [fieldL : Field L]
  [numberL : NumberField L]
  degree : Module.finrank ℚ L=G.e
  discr : F.D=lg (Discriminant.abs L)/G.e
  frame : (∑' v,contribution G d v (Discriminant.make v degree) n) ≤
    G.symR n/(G.e*Sym.rank n)*(G.symB n-G.e*Sym.G n) +
    G.e*(∑' v,flagPower d g n v) + F.packetTerms + F.scalarTerms + F.metric

attribute [local instance] Presentation.fieldL Presentation.numberL

def Presentation.weighed {F : Packet G n} {g : Metric} {d : Data X Y}
    (h : Presentation F g d) : Weighed F g d where
  D := Discriminant.abs h.L
  hd := Discriminant.abs_pos h.L
  discr := h.discr
  b := fun v => Discriminant.make v h.degree
  frame := h.frame

def Presentations (K : Type) [Field K] [NumberField K] :=
  ∀ P, Positive.Supported P → ∀ (g : Metric) (X Y : K), X≠0 ∨ Y≠0 →
    ∀ d : Data X Y, d.Stable P → ∀ N,4≤N → ∀ ε : ℝ,0<ε →
      ∃ n : ℕ,0<n ∧ Even n ∧ ∃ (G : Grid P N) (F : Packet G n),
        Nonempty (Presentation F g d) ∧ F.error (arch g X Y) ≤ ε*G.e*Sym.J n

theorem Presentations.stages (h : Presentations K) : Stages (Local.Cp.atlas K) := by
  apply Frames.stages
  intro P hs g X Y hx d hd N hN ε hε
  obtain ⟨n,hp,hn,G,F,⟨hw⟩,he⟩ := h P hs g X Y hx d hd N hN ε hε
  exact ⟨n,hp,hn,G,F,⟨hw.weighed⟩,he⟩

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Presentation.weighed
#print axioms FC.Fibre.ATG.H.Power.Presentations.stages
