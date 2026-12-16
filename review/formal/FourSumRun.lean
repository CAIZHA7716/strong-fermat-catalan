import FourSum

namespace FC.Four

theorem sum_checked : scanSum=true := by native_decide

theorem sum_closed {x z y n : ℕ} (hn : 7 ≤ n) (hp : Primitive (x^2) (z^4) (y^n))
    (he : x^2+z^4=y^n) (h : Box 92 (x^2) (z^4) (y^n)) : False :=
  sum_sound sum_checked hn hp he h

end FC.Four
#print axioms FC.Four.sum_closed
