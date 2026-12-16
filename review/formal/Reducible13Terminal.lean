import Reducible13Combine
import Dual24TraceRun
import Reducible13Run

/-! Join the two native trace certificates after the small box is known. -/
set_option autoImplicit false
namespace FC.Thirteen.Dual

theorem terminal_one {a : ℕ} {b c : ℤ} (hs : Papers.signed 13 a b c) (hc : 2≤c.natAbs)
    (hy : b.natAbs<2^96) (hu : c.natAbs<2^20) (h : Counts13 a b c) : False :=
  terminal_if hs hc hy hu h complete Red.complete

theorem terminal_counts (h : BoxCounts13) {a : ℕ} {b c : ℤ}
    (hs : Papers.signed 13 a b c) (hc : 2≤c.natAbs) (hy : b.natAbs<2^96)
    (hu : c.natAbs<2^20) : False :=
  terminal_one hs hc hy hu (h a b c hs hc hy hu)

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.terminal_one
#print axioms FC.Thirteen.Dual.terminal_counts
