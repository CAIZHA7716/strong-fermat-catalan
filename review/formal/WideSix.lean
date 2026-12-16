import Fifth
import WideHeight

set_option autoImplicit false
namespace FC

def sixWide : List ℕ := (powers 56 6 56).eraseDups

def test56 : Bool := sixWide.all fun b => sixWide.all fun c => pairOK b c

theorem check56_sound (hcheck : test56=true) {p q x y z : ℕ} (hp : 6 ≤ p)
    (hq : 6 ≤ q) (h : Primitive (x^2) (y^p) (z^q))
    (box : Box 56 (x^2) (y^p) (z^q)) : False := by
  unfold Box mx at box
  have hy : y^p ∈ sixWide :=
    List.mem_eraseDups.mpr (mem_powers (by decide) hp (Or.inl rfl) h.2.1 (by omega))
  have hz : z^q ∈ sixWide :=
    List.mem_eraseDups.mpr (mem_powers (by decide) hq (Or.inl rfl) h.2.2.1 (by omega))
  exact pair_ok_sound (List.all_eq_true.mp (List.all_eq_true.mp hcheck _ hy) _ hz) h

theorem checked56 : test56 = true := by native_decide

open Fifth in
theorem check115_sound (short : scan (powers 115 7 8) 20=true)
    (long : scan longValues 17=true) {x y z q : ℕ} (hq : 7 ≤ q)
    (hp : Primitive (x^2) (y^5) (z^q))
    (box : Box (wideBits5 q) (x^2) (y^5) (z^q)) : False := by
  unfold Box mx wideBits5 at box
  by_cases h : 9 ≤ q
  · rw [ite_eq_left h] at box
    have hy : y < width 100 5 := width_ok (by decide) (by omega)
    exact scan_sound (by exact hy) (mem_powers (by decide) h (Or.inl rfl)
      hp.2.2.1 (by omega)) hp long
  · rw [ite_eq_right h] at box
    have hy : y < width 115 5 := width_ok (by decide) (by omega)
    exact scan_sound (by exact hy) (mem_powers (by decide) hq (Or.inr (by omega))
      hp.2.2.1 (by omega)) hp short

end FC
#print axioms FC.check56_sound
#print axioms FC.checked56
#print axioms FC.check115_sound
