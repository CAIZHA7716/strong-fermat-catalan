import ATGMarkPacket
import ATGMarkTables

/-! The finite comparison is the numerical image of H's weighted
frame bound after grouping by the initial finite places. We state
the remaining local volume identity and the frame inequality
explicitly. The transfer and cancellation below are unconditional
implications, not a construction of a weighted frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet Spectral FeeBridge
variable {K : Type} [Field K] [NumberField K] {X Y : K} {P : Gain.Profile}
  {N n : ℕ} {T : Atlas K} {g : Metric} {d : Data X Y} {G : Grid P N}

def flagPower (d : Data X Y) (g : Metric) (n : ℕ) (v : Site K) :=
  mass v* ∑ i∈Finset.range (n+1),
    d.w v*Sym.center n i*Sym.length n (line g (d.a v)) i

theorem flagPower_sum (d : Data X Y) (g : Metric) (n : ℕ) :
    HasSum (flagPower d g n)
      (Sym.J n*(∑' v,mass v*(d.w v*line g (d.a v)))) := by
  refine ((d.fee_summable g).hasSum.mul_left (Sym.J n)).congr_fun ?_
  intro v
  rw [flagPower,Sym.flags]
  ring

namespace Packet

/-- Reported weighted volumes on the symmetric block and the
weighted different by original finite place. The two equalities
are the local transfer in H (including pullback to an extension).
The inequality is D with its scalar volumes moved to the right. -/
structure Comparison (F : Packet G n) (T : Atlas K) (g : Metric) (d : Data X Y) where
  different : Site K → ℝ
  volume : Site K → ℝ
  sum_diff : HasSum different F.D
  block : ∀ v, volume v =
    G.e*(Sym.J n*(mass v*d.localGain T P v + adjust X Y v*R (rev P))+
      Sym.rank n*n^2*traceContact N v) + different v/2*G.symSquare n
  frame : (∑' v,volume v) ≤
    G.symR n/(G.e*Sym.rank n)*(G.symB n-G.e*Sym.G n) +
    G.e*(∑' v,flagPower d g n v) + F.packetTerms + F.scalarTerms + F.metric

variable {F : Packet G n}

theorem Comparison.sum (c : F.Comparison T g d) (ha : Local.Presented T)
    (hs : Positive.Supported P) (hx : X≠0 ∨ Y≠0) :
    HasSum c.volume
      (G.e*(Sym.J n*((∑' v,mass v*d.localGain T P v) +
          (arch g X Y-projective g X Y)*R (rev P))+
        Sym.rank n*n^2*charges (Trace.pieces N)) + F.D/2*G.symSquare n) := by
  have h₁ := (d.all_gain ha hs hx).hasSum.add ((adjust_sum g X Y).mul_right (R (rev P)))
  have h₂ := (h₁.mul_left (Sym.J n)).add
    ((traceContact_sum K N).mul_left (Sym.rank n*n^2))
  exact ((h₂.mul_left (G.e:ℝ)).add
    ((c.sum_diff.div_const 2).mul_right (G.symSquare n))).congr_fun c.block

theorem Comparison.weighted (c : F.Comparison T g d) (ha : Local.Presented T)
    (hs : Positive.Supported P) (hx : X≠0 ∨ Y≠0) (hN : 4≤N) (hn : Even n) :
    G.e*Sym.J n*((∑' v,balance g d T P v) - mark P (projective g X Y) -
        (CP (rev P)+opposite P)/2) ≤
      G.e*(Sym.rank n*n^2)*Trace.W N + F.error (arch g X Y) := by
  have h := c.frame
  have he : 0<(G.e:ℝ) := by exact_mod_cast G.positive
  have hr : 0<Sym.rank n := by unfold Sym.rank;positivity
  rw [(c.sum ha hs hx).tsum_eq,(flagPower_sum d g n).tsum_eq,
    G.symR_eq hs hN hn,G.symB_eq hs hN hn,mul_div_cancel_left₀ _ (mul_pos he hr).ne'] at h
  have hh := F.cancel (arch g X Y)
  rw [target,G.volume_eq hs hN hn] at hh
  have hb : (∑' v,balance g d T P v) =
      (∑' v,mass v*d.localGain T P v)-(∑' v,mass v*(d.w v*line g (d.a v))) := by
    unfold balance
    simp_rw [mul_sub]
    exact (d.all_gain ha hs hx).tsum_sub (d.fee_summable g)
  rw [hb,mark_eq,Trace.W]
  linarith only [h,hh]

theorem Comparison.transfer (c : F.Comparison T g d) (ha : Local.Presented T)
    (hs : Positive.Supported P) (hx : X≠0 ∨ Y≠0) (hN : 4≤N)
    (hn : Even n) (hp : 0<n) :
    (∑' v,balance g d T P v) ≤ mark P (projective g X Y) +
      (CP (rev P)+opposite P)/2 + Sym.rank n*n^2/Sym.J n * Trace.W N +
      F.error (arch g X Y) / (G.e*Sym.J n) := by
  have he : 0<(G.e:ℝ) := by exact_mod_cast G.positive
  have hj := Sym.J_pos hp
  have h := c.weighted ha hs hx hN hn
  have hh := (le_div_iff₀ (mul_pos he hj)).mpr ((mul_comm _ _).trans_le h)
  conv_rhs at hh => rw [add_div]
  have eq : G.e*(Sym.rank n*n^2)*Trace.W N/(G.e*Sym.J n) =
      Sym.rank n*n^2/Sym.J n * Trace.W N := by field_simp
  rw [eq] at hh
  linarith only [hh]

end Packet
end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.Packet.Comparison.sum
#print axioms FC.Fibre.ATG.H.Packet.Comparison.weighted
#print axioms FC.Fibre.ATG.H.Packet.Comparison.transfer
