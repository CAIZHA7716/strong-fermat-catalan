import DiffCheck

/-! Computational witnesses, each sign freshly generated from modular arithmetic. -/
set_option autoImplicit false
namespace FC.Diff
open FC.Fifth.Order Factors

def fourBits (n : ℕ) := if n=6 then 68 else 54
def sixBits (m g : ℕ) := if m=4 then (if g=1 then 67 else 51)
                                    else (if g=1 then 73 else 65)

def fourCheck := (List.range 56).all fun n =>
  if n<6 then true else scanAll 1 n 2 (fourBits n) && scanAll 2 n 2 (fourBits n)

theorem four_checked : fourCheck=true := by native_decide
theorem six4_checked : scanFor square 1 4 3 67 && scanFor square 2 4 3 51 := by native_decide
theorem six5_checked : scanAll 1 5 3 73 && scanAll 2 5 3 65 := by native_decide

theorem cutoff {n z g d e u v : ℕ} (hp : Pair n (z^2) g d e u v)
    (hb : Box (fourBits n) ((3-g)*z^2) d e) : n < 56 := by
  by_contra! h
  have hnot : n≠6 := by omega
  simp only [Box,mx,fourBits,hnot,ite_false] at hb
  have hu : u^n < 2^56 := by
    rw [←hp.dpow]
    rcases hp.gcdCase with rfl|rfl <;> norm_num <;> omega
  have he : v^n < 2^56 := by rw [← hp.epow]; omega
  have small : ∀ w : ℕ, w^n < 2^56 → 0<w^n → w^n=1 := by
    intro w hl hg
    by_cases h0 : w=0
    · rw [h0,zero_pow (by omega : n≠0)] at hg
      omega
    by_cases h1 : w=1
    · simp [h1]
    have hi := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ w) n)
    omega
  rw [← hp.dpow] at hu
  have hd := hp.prim.2.1
  have hu1 : g^2*d=1 := hp.dpow.trans (small u (by rw [←hp.dpow]; exact hu)
    (by rw [←hp.dpow];rcases hp.gcdCase with rfl|rfl <;> positivity))
  have he1 : e=1 := hp.epow.trans (small v he (by rw [←hp.epow];exact hp.prim.2.2.1))
  have hne := hp.ne
  rcases hp.gcdCase with rfl|rfl <;> norm_num at hu1
  omega

theorem four_closed {n z g d e u v : ℕ} (hn : 6≤n) (hp : Pair n (z^2) g d e u v)
    (hb : Box (fourBits n) ((3-g)*z^2) d e) : False := by
  have ha := List.all_eq_true.mp four_checked n (List.mem_range.mpr (cutoff hp hb))
  simp only [show ¬n<6 by omega, ite_false,Bool.and_eq_true] at ha
  apply scan_all_sound (by omega) (by decide) hp hb
  rcases hp.gcdCase with rfl|rfl
  · exact ha.1
  · exact ha.2

theorem six4_closed {z g d e u v : ℕ} (hp : Pair 4 (z^3) g d e u v)
    (hb : Box (sixBits 4 g) ((3-g)*z^3) d e) (hs : d+e=(3-g)*z^3) : False := by
  have ha := six4_checked
  rw [Bool.and_eq_true] at ha
  apply scan_sound (by decide) (by decide) hp hb (s:=square) ((Nat.add_comm _ _).trans hs)
  rcases hp.gcdCase with rfl|rfl
  · exact ha.1
  · exact ha.2

theorem six5_closed {z g d e u v : ℕ} (hp : Pair 5 (z^3) g d e u v)
    (hb : Box (sixBits 5 g) ((3-g)*z^3) d e) : False := by
  have ha := six5_checked
  rw [Bool.and_eq_true] at ha
  apply scan_all_sound (by decide) (by decide) hp hb
  rcases hp.gcdCase with rfl|rfl
  · exact ha.1
  · exact ha.2

end FC.Diff
#print axioms FC.Diff.four_closed
#print axioms FC.Diff.six4_closed
#print axioms FC.Diff.six5_closed
