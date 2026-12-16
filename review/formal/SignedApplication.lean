import ATGAssembly
import ATGGlobalSupport
import LiteratureLow
import LiteratureFifth
import LiteratureEdwards
import LiteratureFNS

/-! External inputs in geometric and signed arithmetic form.
The classification at 13 is a separate argument. Replacing it by
a proof of the nonunit assertion leaves all other proofs unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC
namespace Fibre.ATG

def Geometric : Prop :=
  ∀ L : Subfield ℂ, ∀ [NumberField L] [IsGalois ℚ L],
    ∃ T : Atlas L, Local.Presented T ∧ SingleMark T

theorem Geometric.read (h : Geometric) : Principle := by
  intro L hf hg
  obtain ⟨T,hl,hs⟩ := h L
  exact hs.law hl

end Fibre.ATG

namespace Papers
structure Other : Prop where
  beal : BealStatement
  bruin : Bruin
  darmonMerel : DarmonMerel
  lower : Low
  n11 : AtEleven
  edwards : Edwards
  frobenius : FNSCounts

theorem Other.lit (h : Other) (c : Covers 2 3 13) : Literature where
  beal := h.beal
  fourFive := h.bruin.covers
  fiveFive := h.darmonMerel.excludes
  old := h.lower.old
  eleven := eleven h.n11
  thirteen := c
  edwards := h.edwards.project

def Nonunit13 : Prop :=
  ∀ (a : ℕ) (y z : ℤ), signed 13 a y z → 2≤z.natAbs → False

end Papers

theorem from_signed (g : Fibre.ATG.Geometric) (lit : Papers.Other)
    (n13 : Papers.AtThirteen) : Strong :=
  from_atg g.read (lit.lit (Papers.thirteen n13)) lit.frobenius.read

theorem from_nonunit (g : Fibre.ATG.Geometric) (lit : Papers.Other)
    (n13 : Papers.Nonunit13) : Strong :=
  from_atg g.read (lit.lit (Papers.reduceThirteen (lit.lower.old 7 (Or.inl rfl)) n13))
    lit.frobenius.read

end FC
#check FC.from_signed
#check FC.from_nonunit
#print axioms FC.Fibre.ATG.Geometric.read
#print axioms FC.Papers.Other.lit
#print axioms FC.from_signed
#print axioms FC.from_nonunit
