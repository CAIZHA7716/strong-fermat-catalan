import ATGMarkGrid
import ATGMarkMoment

/-! The weight and leading-volume terms on the finite grid.
The row orders are natural numbers; no real-valued rounding
convention is implicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.H.Grid
open Jet FeeBridge
variable {P : Gain.Profile} {N n : ℕ} (G : Grid P N)

abbrev Orders := Fin G.count → ℕ

def mono (n : ℕ) (i : Fin (n+1)) : G.Orders :=
  fun s => n*G.t s-(n/2)*G.a s+G.a s*i.val

def massR (f : G.Orders) := ∑ s,G.r s*f s
def massB (f : G.Orders) := ∑ s,G.b s*f s
def square (f : G.Orders) := ∑ s,G.r s*(f s:ℝ)^2

def symR (n : ℕ) := ∑ i,G.massR (G.mono n i)
def symB (n : ℕ) := ∑ i,G.massB (G.mono n i)
def symSquare (n : ℕ) := ∑ i,G.square (G.mono n i)

def volume (n : ℕ) (height : ℝ) :=
  ∑ s,G.r s * ∑ i,(G.mono n i s:ℝ)*Sym.length n height i.val

theorem mono_eq (hs : Positive.Supported P) (hN : 4≤N) (hn : Even n)
    (i : Fin (n+1)) (s : Fin G.count) :
    (G.mono n i s:ℝ)=Sym.order n (G.a s) (G.t s) i.val :=
  (Sym.integral_order hn (Trace.majorizes hs hN (G.left s)) i.val).symm

theorem at_slot (hs : Positive.Supported P) (hN : 4≤N) (hn : Even n)
    (s : Fin G.count) :
    (∑ i,(G.mono n i s:ℝ))=Sym.rank n*n*G.t s := by
  simp_rw [G.mono_eq hs hN hn]
  rw [Fin.sum_univ_eq_sum_range (Sym.order n (G.a s) (G.t s)),Sym.total]

theorem symR_eq (hs : Positive.Supported P) (hN : 4≤N) (hn : Even n) :
    G.symR n=G.e*Sym.rank n*(n*R (Trace.pieces N)) := by
  rw [symR]
  simp only [massR]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,G.at_slot hs hN hn,mul_left_comm (G.r _) (Sym.rank n*n)]
  rw [←Finset.mul_sum,G.r_trace]
  ring

theorem symB_eq (hs : Positive.Supported P) (hN : 4≤N) (hn : Even n) :
    G.symB n=G.e*Sym.rank n*(n*Trace.B N) := by
  rw [symB]
  simp only [massB]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,G.at_slot hs hN hn,mul_left_comm (G.b _) (Sym.rank n*n)]
  rw [←Finset.mul_sum,G.b_trace]
  ring

theorem volume_at (hs : Positive.Supported P) (hN : 4≤N) (hn : Even n)
    (h : ℝ) (s : Fin G.count) :
    (∑ i,(G.mono n i s:ℝ)*Sym.length n h i.val) =
      Sym.J n*G.a s*h+n*G.t s*Sym.G n := by
  simp_rw [G.mono_eq hs hN hn]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => Sym.order n (G.a s) (G.t s) i*Sym.length n h i),Sym.heights]

theorem volume_eq (hs : Positive.Supported P) (hN : 4≤N) (hn : Even n)
    (h : ℝ) :
    G.volume n h = G.e*Sym.J n*R (rev P)*h + G.e*(n*R (Trace.pieces N))*Sym.G n := by
  have he (s : Fin G.count) :
      G.r s * (Sym.J n*G.a s*h+n*G.t s*Sym.G n) =
        G.r s*G.a s*(Sym.J n*h)+G.r s*G.t s*(n*Sym.G n) := by ring
  unfold volume
  simp_rw [G.volume_at hs hN hn,he]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,G.r_mark hs hN,G.r_trace]
  ring

end FC.Fibre.ATG.H.Grid
#print axioms FC.Fibre.ATG.H.Grid.symR_eq
#print axioms FC.Fibre.ATG.H.Grid.symB_eq
#print axioms FC.Fibre.ATG.H.Grid.volume_eq
