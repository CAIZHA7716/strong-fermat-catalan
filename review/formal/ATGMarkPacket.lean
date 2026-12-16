import ATGMarkGridPower

/-! Numerical part of a finite presentation in H. AΓ, contacts,
the determinant term, and the operator bound are retained jointly
from the same presentation. Only the level dimensions are needed
to transport the discriminant contribution. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Fibre.ATG.H
open FeeBridge Jet

variable {P : Gain.Profile} {N n : ℕ} {G : Grid P N}

structure Packet (G : Grid P N) (n : ℕ) where
  k : ℕ
  pos : 0<k
  aux : ℕ
  m : ℕ
  hm : 2≤m
  depth : Fin m → ℕ
  deep : ∀ l,0<depth l
  total : (∑ l,(2:ℝ)^(-(depth l:ℤ)))=1
  leaf : Fin k → Fin m → G.Orders
  binary : ∀ i l s,leaf i l s≤1
  scalar : Fin aux → G.Orders
  levels : ∀ s b, Sym.level (fun i => ∑ l,leaf i l s) b =
    Sym.level (fun i => G.mono n i s) b+Sym.level (fun j => scalar j s) b
  D : ℝ
  A : G.Orders → ℝ
  C : G.Orders → ℝ
  logDet : Fin G.count → ℝ
  Λ : ℝ
  bound : 1≤Λ

namespace Packet
variable (F : Packet G n)

def q (i : Fin F.k) : G.Orders := fun s => ∑ l,F.leaf i l s
def c (l : Fin F.m) := (2:ℝ)^(-(F.depth l:ℤ))

def W (f : G.Orders) :=
  F.A f+F.D/2*G.square f + G.massB f*G.massR f/G.e - F.C f

def dispersion :=
  ∑ i,((∑ l,F.W (F.leaf i l)/F.c l)-F.W (F.q i))

def residue := ∑ j,F.W (F.scalar j)

def target (G : Grid P N) (n : ℕ) :=
  G.e*(Sym.rank n*n^2*Trace.A N+Sym.J n/2*(CP (rev P)+opposite P))

def archError :=
  (∑ i,F.A (F.q i))-(∑ j,F.A (F.scalar j))-target G n

def metric := (∑ s,G.r s*F.logDet s) + Real.log F.Λ * (∑ i,G.massR (F.q i))
def metricError (h : ℝ) := F.metric-G.volume n h
def error (h : ℝ) := F.dispersion+F.residue+F.archError+F.metricError h

def packetTerms :=
  ∑ i,(F.C (F.q i)-G.massB (F.q i)*G.massR (F.q i)/G.e + ∑ l,F.W (F.leaf i l)/F.c l)

def scalarTerms :=
  ∑ j,(G.massR (F.scalar j)/G.e * G.massB (F.scalar j)-F.C (F.scalar j))

theorem conservation :
    (∑ i,G.square (F.q i))=G.symSquare n + (∑ j,G.square (F.scalar j)) := by
  unfold Grid.symSquare Grid.square
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs =>
    arg 1
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←mul_add]
  exact congrArg (G.r s * ·) (Sym.squares (fun i => F.q i s) (fun i => G.mono n i s)
    (fun j => F.scalar j s) (F.levels s))

theorem first :
    F.packetTerms-F.dispersion =
      (∑ i,F.A (F.q i))+F.D/2*(∑ i,G.square (F.q i)) := by
  rw [packetTerms,dispersion,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold W
  ring

theorem second :
    F.residue-F.scalarTerms =
      (∑ j,F.A (F.scalar j))+F.D/2*(∑ j,G.square (F.scalar j)) := by
  rw [residue,scalarTerms,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [W]
  ring

theorem cancel (h : ℝ) :
    F.packetTerms+F.scalarTerms+F.metric-F.D/2*G.symSquare n =
      target G n+G.volume n h+F.error h := by
  have h₁ := F.first
  rw [F.conservation] at h₁
  rw [error,archError,metricError]
  linarith only [h₁,F.second]

end Packet
end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.Packet.conservation
#print axioms FC.Fibre.ATG.H.Packet.cancel
