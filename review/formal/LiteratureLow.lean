import LiteratureSigns

/-! The named rows use absolute bases in the order (square, cube,
last power). Only the explicit signed results are assumptions.
Membership in the ten-value table is checked in the kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FC.Papers

def basic : List Triple := [(3,2,1)]
def seven : List Triple :=
  [(3,2,1),(71,17,2),(2213459,1414,65),(15312283,9262,113),(21063928,76271,17)]
def eight : List Triple := [(3,2,1),(30042907,96222,43)]
def revEight : List Triple := [(1549034,15613,33)]
def nine : List Triple := [(3,2,1),(13,7,2)]

structure Low : Prop where
  mordellPlus : Direct 6 basic
  mordellMinus : Reverse 6 []
  pss : Direct 7 seven
  bruin8 : Direct 8 eight
  bruinRev : Reverse 8 revEight
  bruin9 : Direct 9 nine
  brown : Direct 10 basic
  dahmen : Reverse 10 []
  siksekStoll : Direct 15 basic

def AtEleven := Direct 11 basic
def AtThirteen := Direct 13 basic

theorem Low.old (h : Low) (n : ℕ) (hn : Old23 n) : Covers 2 3 n := by
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · exact odd_cases (by decide) h.pss (by decide +kernel)
  · exact even_cases (by decide) h.bruin8 h.bruinRev (by decide +kernel) (by decide +kernel)
  · exact odd_cases (by decide) h.bruin9 (by decide +kernel)
  · exact even_cases (by decide) h.brown h.dahmen (by decide +kernel) (by decide +kernel)
  · exact Covers.mult3
      (even_cases (by decide) h.mordellPlus h.mordellMinus (by decide +kernel)
        (by decide +kernel)) (by decide)
  · exact odd_cases (by decide) h.siksekStoll (by decide +kernel)

theorem eleven (h : AtEleven) : Covers 2 3 11 :=
  odd_cases (by decide) h (by decide +kernel)

theorem thirteen (h : AtThirteen) : Covers 2 3 13 :=
  odd_cases (by decide) h (by decide +kernel)

theorem reduceThirteen (h7 : Covers 2 3 7)
    (h : ∀ (a : ℕ) (y z : ℤ), signed 13 a y z → 2≤z.natAbs → False) :
    Covers 2 3 13 := by
  intro a b c hp
  by_cases hc : c=1
  · subst c
    simpa only [one_pow] using h7 a b 1 (by simpa only [one_pow] using hp)
  obtain ⟨y,z,hs,hb,hz⟩ := odd_sign (by decide) hp
  have hn := hs.2.2.1
  exact (h _ _ _ hs (by omega)).elim

end FC.Papers
#print axioms FC.Papers.Low.old
#print axioms FC.Papers.eleven
#print axioms FC.Papers.thirteen
#print axioms FC.Papers.reduceThirteen
