import Dual24Trace

/-! A terminal certificate over all signs and all seven reference models.
The only computation-specific trusted step in this module is native_decide. -/
namespace FC.Thirteen.Dual
open Trace

theorem complete : run boundY boundC (tables 13 (data 401)) = true := by
  native_decide

theorem terminal {a : ℕ} {b c : ℤ} (f : Mod13) (ha : 0<a)
    (hb : b≠0) (hc : 2 ≤ c.natAbs) (hg : b.natAbs.Coprime c.natAbs)
    (he : (a:ℤ)^2+b^3=c^13) (hy : b.natAbs < 2^96)
    (hu : c.natAbs<2^20) : False := by
  exact run_sound f ha hb hc hg he (by unfold boundY; omega) hu complete

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.complete
#print axioms FC.Thirteen.Dual.terminal
