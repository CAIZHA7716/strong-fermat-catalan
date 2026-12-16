import ATGMarkSufficient
import Dual24Application
import Dual24TraceRun

/-! Complete reduction of index 13 to the same point-count statement
used at the larger primes. The geometric input is separated from all
arithmetic inputs. No auxiliary arithmetic of the 13-division field
beyond the trace implication occurs in this argument. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC
open Fibre

namespace Papers
def AtThirteenTraces : Prop := ∀ (a : ℕ) (b c : ℤ), signed 13 a b c → 2≤c.natAbs →
    Frobenius 13 a b c

def AllTraces : Prop := ∀ (p a : ℕ) (b c : ℤ), 13≤p → p.Prime → signed p a b c →
    2≤c.natAbs → Frobenius p a b c

theorem AtThirteenTraces.read (h : AtThirteenTraces) : Thirteen.Mod13 := by
  intro a b c ha hb hc hg he
  exact (h a b c ⟨ha,hb,by omega,hg,he⟩ hc).index

theorem AllTraces.thirteen (h : AllTraces) : AtThirteenTraces :=
  fun a b c => h 13 a b c le_rfl (by decide)

theorem AllTraces.larger (h : AllTraces) : FNSCounts :=
  fun p a b c hp => h p a b c (by omega)

end Papers

namespace Thirteen.Dual

theorem box_from_traces (h : Papers.AtThirteenTraces) : ExcludedInBox := by
  intro a b c hs hc hy hu
  exact terminal h.read hs.1 hs.2.1 hc hs.2.2.2.1 hs.2.2.2.2 hy hu

theorem nonunit_of_traces (g : ATG.Geometric) (h : Papers.AtThirteenTraces) :
    Papers.Nonunit13 := nonunit g (box_from_traces h)

end Thirteen.Dual

theorem from_dual (g : ATG.Geometric) (lit : Papers.Other) (tr : Papers.AtThirteenTraces) :
    Strong := from_nonunit g lit (Thirteen.Dual.nonunit_of_traces g tr)

theorem from_finite_comparisons (g : ATG.FiniteComparisons) (lit : Papers.Other)
    (tr : Papers.AtThirteenTraces) : Strong := from_dual g.geometric lit tr

theorem from_common_traces (g : ATG.FiniteComparisons)
    (beal : BealStatement) (bruin : Papers.Bruin) (merel : Papers.DarmonMerel)
    (low : Papers.Low) (eleven : Papers.AtEleven) (ed : Papers.Edwards)
    (tr : Papers.AllTraces) : Strong :=
  from_finite_comparisons g ⟨beal,bruin,merel,low,eleven,ed,tr.larger⟩ tr.thirteen

end FC
#check FC.from_common_traces
#print axioms FC.Thirteen.Dual.nonunit_of_traces
#print axioms FC.from_common_traces
