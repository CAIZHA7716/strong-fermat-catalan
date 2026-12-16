import WidePart0
import WidePart1
import WidePart2
import WidePart3
import WidePart4
import WidePart5
import WidePart6
import WidePart7
import WideSix
import FifthRun
import SixRun

set_option autoImplicit false
namespace FC
open Fifth

theorem checked115 : scan (powers 115 7 8) 20 = true :=
  scan_eight wide0 wide1 wide2 wide3 wide4 wide5 wide6 wide7

structure PQExclusions : Prop where
  high : ∀ p q, 6 ≤ p → 6 ≤ q → Excludes 2 p q
  fiveHigh : ∀ q, 7 ≤ q → Excludes 2 5 q

theorem from_tight (g : UniformGeometryPQ) : PQExclusions where
  high := fun _ _ hp hq _ _ _ h => six_closed hp hq h (height_high g hp hq h)
  fiveHigh := fun _ hq _ _ _ h => five_closed hq h (height_five g hq h)

theorem from_loose (g : LooseGeometryPQ) : PQExclusions where
  high := fun _ _ hp hq _ _ _ h => check56_sound checked56 hp hq h (wide_high g hp hq h)
  fiveHigh := fun _ hq _ _ _ h =>
    check115_sound checked115 long_checked hq h (wide_five g hq h)

end FC
#print axioms FC.from_tight
#print axioms FC.from_loose
