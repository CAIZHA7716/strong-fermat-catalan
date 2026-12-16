import FifthPart0
import FifthPart1
import FifthPart2
import FifthPart3
import FifthPart4
import FifthPart5
import FifthPart6
import FifthPart7
import Fifth

set_option autoImplicit false
namespace FC.Fifth

theorem scan_eight {L : List ℕ} {k : ℕ}
    (h0 : allSigns L k 0 = true)
    (h1 : allSigns L k 1 = true)
    (h2 : allSigns L k 2 = true)
    (h3 : allSigns L k 3 = true)
    (h4 : allSigns L k 4 = true)
    (h5 : allSigns L k 5 = true)
    (h6 : allSigns L k 6 = true)
    (h7 : allSigns L k 7 = true)
    : scan L k = true := by
  unfold scan
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide +kernel]
  simp only [List.all_cons, h0,h1,h2,h3,h4,h5,h6,h7,List.all_nil,Bool.and_self]

theorem short_checked : scan shortValues 19=true :=
  scan_eight block0.1 block1.1 block2.1 block3.1 block4.1 block5.1 block6.1 block7.1

theorem long_checked : scan longValues 17=true :=
  scan_eight block0.2 block1.2 block2.2 block3.2 block4.2 block5.2 block6.2 block7.2

theorem five_closed {x y z q : ℕ} (hq : 7 ≤ q)
    (hp : Primitive (x^2) (y^5) (z^q)) (box : Box (bits5 q) (x^2) (y^5) (z^q)) :
    False := five_sound short_checked long_checked hq hp box

end FC.Fifth
#print axioms FC.Fifth.scan_eight
#print axioms FC.Fifth.five_closed
