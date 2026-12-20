import FifthParents
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
namespace SFC5

def reps : List (ℚ × ℚ) :=
  [(1,4), (1/2,11/4), (19/3,404/9), (79/44,13361/1936),
    (181/1435,4677364/2059225), (32479/11514,1612186411/132572196),
    (2165881/642727,6499054173604/413097996529),
    (20209601/92885672,20188985439712961/8627748062891584)]
def values := reps.map (fun z => z.1^2)
def moves (u v : ℚ) : List ℚ :=
  [u^2, -((v-2*u)/(u^2+1))^2, -((v+2*u)/(u^2+1))^2]
def dup (r : ℚ) := (r^2-5)^2 / (4*r*(r^2+10*r+5))

theorem closed :
    ∀ z ∈ reps, z.2^2=(z.1^2)^2+10*z.1^2+5 ∧
      ∀ r ∈ moves z.1 z.2, 2^68 ≤ H (dup r) ∨ dup r ∈ values := by
  decide +kernel

end SFC5
#print axioms SFC5.closed
