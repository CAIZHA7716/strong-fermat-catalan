import ATGCovers
import ATGSides

/-! Assemble the Diophantine application with a single geometric
principle. This is a conditional theorem. In particular no analytic
claim about the atlas, or external result on exponents, is postulated
as an axiom of Lean. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG

theorem Principle.residual (h : Principle) : Residual :=
  ⟨h.fourth,Octic.Roots.realize h.octic,X.Roots.realize h.x,
    D.Roots.realize h.d,Gauss.Roots.realize h.gauss⟩

theorem Principle.spectra (h : Principle) : Spectra :=
  ⟨h.wide,h.residual,h.cubic⟩

theorem Principle.mixed (h : Principle) {p q : ℕ} (hp : 4≤p) (hq : 6≤q) :
    Excludes 2 p q := FC.Fibre.mixed h.wide h.residual hp hq

theorem Principle.prime (h : Principle) (f : Trace.FNS) {n a b c : ℕ}
    (hn : 17≤n) (pr : n.Prime) (hc : 2≤c) : ¬ Primitive (a^2) (b^3) (c^n) :=
  h.cubic.jets.prime f hn pr hc

theorem Principle.twentyFive (h : Principle) (ed : Forms.EdwardsProjection)
    {a b c : ℕ} (hc : 2≤c) : ¬ Primitive (a^2) (b^3) (c^25) :=
  h.cubic.jets.twentyFive ed hc

end FC.Fibre.ATG
namespace FC

theorem from_atg (h : Fibre.ATG.Principle) (lit : Literature) (tr : Trace.FNS) :
    Strong := from_jets lit tr h.spectra

end FC
#check FC.from_atg
#check FC.Fibre.ATG.Principle.mixed
#check FC.Fibre.ATG.Principle.prime
#check FC.Fibre.ATG.Principle.twentyFive
#print axioms FC.Fibre.ATG.Principle.spectra
#print axioms FC.Fibre.ATG.Principle.mixed
#print axioms FC.Fibre.ATG.Principle.prime
#print axioms FC.Fibre.ATG.Principle.twentyFive
#print axioms FC.from_atg
