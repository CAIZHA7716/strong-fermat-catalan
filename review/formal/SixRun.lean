import Finite

set_option autoImplicit false
namespace FC

-- This one computation uses the native compiler as a trusted component.
theorem six_checked : sixCheck = true := by native_decide

theorem six_closed {p q x y z : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q)
    (h : Primitive (x^2) (y^p) (z^q)) (box : Box 53 (x^2) (y^p) (z^q)) :
    False := six_sound six_checked hp hq h box
end FC
#print axioms FC.six_checked
#print axioms FC.six_closed
