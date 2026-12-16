import Reducible13Trace

/-! Native evaluation of the 401-prime-cutoff finite certificate.
This file uses Lean's native decision procedure. The arithmetic
soundness proof and the character reduction are in independent files. -/
namespace FC.Thirteen.Red

theorem complete : test = true := by
  native_decide

theorem terminal {a : ℕ} {b c : ℤ} (hred : RedMatches a b c)
    (hb : b≠0) (hc : 2 ≤ c.natAbs) (hg : b.natAbs.Coprime c.natAbs)
    (he : (a:ℤ)^2+b^3=c^13) (hy : b.natAbs < 2^96)
    (hu : c.natAbs<2^20) : False :=
  signed hred hb hc hg he hy hu complete

end FC.Thirteen.Red
#print axioms FC.Thirteen.Red.complete
#print axioms FC.Thirteen.Red.terminal
