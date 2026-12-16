import ATGMarkDisc
import ATGMarkLimit

/-! The local comparison field and the global different sum are consequences. The remaining finite input is the frame inequality for the actual weighted extension volumes and the packet estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet

variable {K : Type} [Field K] [NumberField K] {X Y : K}
    {N n : ℕ} {P : Gain.Profile} {G : Grid P N}

structure Weighed (F : Packet G n) (g : Metric) (d : Data X Y) where
  D : ℕ
  hd : 0<D
  discr : F.D=lg D/G.e
  b : ∀ v : Site K,Mix v G.e D
  frame : (∑' v,contribution G d v (b v) n) ≤
    G.symR n/(G.e*Sym.rank n)*(G.symB n-G.e*Sym.G n) +
    G.e*(∑' v,flagPower d g n v) + F.packetTerms + F.scalarTerms + F.metric

def Weighed.comparison {F : Packet G n} {g : Metric} {d : Data X Y}
    (h : Weighed F g d) (hs : Positive.Supported P) (hN : 4≤N) (hn : Even n) :
    F.Comparison (Local.Cp.atlas K) g d where
  different := delta G.e h.D
  volume := fun v => contribution G d v (h.b v) n
  sum_diff := by rw [h.discr];exact delta_sum _ _ _
  block v := contribution_eq G d v _ hs hN hn
  frame := h.frame

def Frames (K : Type) [Field K] [NumberField K] :=
  ∀ P, Positive.Supported P → ∀ (g : Metric) (X Y : K), X≠0 ∨ Y≠0 →
    ∀ d : Data X Y, d.Stable P → ∀ N,4≤N → ∀ ε : ℝ,0<ε →
      ∃ n : ℕ,0<n ∧ Even n ∧ ∃ (G : Grid P N) (F : Packet G n),
        Nonempty (Weighed F g d) ∧ F.error (arch g X Y) ≤ ε*G.e*Sym.J n

theorem Frames.stages (h : Frames K) : Stages (Local.Cp.atlas K) := by
  intro P hs g X Y hx d hd N hN ε hε
  obtain ⟨n,hp,hn,G,F,⟨hw⟩,he⟩ := h P hs g X Y hx d hd N hN ε hε
  exact ⟨n,hp,hn,G,F,⟨hw.comparison hs hN hn⟩,he⟩

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Weighed.comparison
#print axioms FC.Fibre.ATG.H.Power.Frames.stages
