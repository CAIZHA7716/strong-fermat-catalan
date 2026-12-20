import RootCount
import Bracket

namespace SFC3.Count
open Signs

variable {j : Coeff ℤ}

theorem disc_cast (j : Coeff ℤ) : disc j.real = ((disc j : ℤ) : ℝ) := by
  simp [disc,Coeff.real]

theorem count_cast (j : Coeff ℤ) : count j.real = count j := by
  unfold count
  rw [disc_cast]
  simp [Coeff.real]

theorem int_count (hd : disc j ≠ 0) :
    ∃ l : List ℝ, Table j.real l ∧ l.length = count j := by
  have hn : disc j.real ≠ 0 := by rw [disc_cast]; exact_mod_cast hd
  rw [← count_cast]
  exact real_count hn

theorem sorted_count (hd : disc j ≠ 0) :
    ∃ l : List ℝ, l.Pairwise (· < ·) ∧ (∀ x, eval j.real x = 0 ↔ x ∈ l) ∧
      l.length = count j := by
  obtain ⟨l,hl,he⟩ := int_count hd
  exact ⟨l,hl.ordered,hl.complete,he⟩

theorem zero_iff (hd : disc j ≠ 0) :
    count j = 0 ↔ ∀ x, eval j.real x ≠ 0 := by
  obtain ⟨l,hl,he⟩ := int_count hd
  rw [← he,List.length_eq_zero_iff]
  constructor
  · rintro rfl x hx
    exact List.not_mem_nil ((hl.complete x).mp hx)
  · intro hn
    cases l with
    | nil => rfl
    | cons a l => exact False.elim (hn a ((hl.complete a).mpr (by simp)))

theorem roots_iff_pos (hd : disc j ≠ 0) :
    (∃ l : List ℝ, Roots j.real l ∧ l.length = count j) ↔ 0 < count j := by
  constructor
  · rintro ⟨l,h,he⟩
    rw [← he]
    cases h <;> simp
  · intro hp
    obtain ⟨l,hl,he⟩ := int_count hd
    exact ⟨l,hl.nonempty (he.symm ▸ hp),he⟩

theorem empty_example :
    let j : Coeff ℤ := ⟨0,1,0,1⟩
    disc j = -4 ∧ count j = 0 ∧ ¬ ∃ l, Roots j.real l ∧ l.length = count j := by
  let j : Coeff ℤ := ⟨0,1,0,1⟩
  have hn : disc j ≠ 0 := by decide
  exact ⟨by decide,by decide,fun h => (by decide : ¬0 < count j) ((roots_iff_pos hn).mp h)⟩

/-- No real factorization is required as input. If the count is zero, the
    approximation premise is impossible, so right is never needed in that case. -/
theorem verify_counted_band (hd : disc j ≠ 0) {s r x y : ℤ} {K : ℝ}
    (band : Bands.Interval K s r) (hs : s ≤ y) (hr : y ≤ r) (hc : Int.gcd x y = 1)
    (rows : Fin (count j) → ℤ × ℤ)
    (ok : ∀ i, 0 < (rows i).2 ∧ (rows i).2 ≤ 2*r ∧ Int.gcd (rows i).1 (rows i).2 = 1 ∧
      bracket j i.val (rows i).1 (rows i).2 (2*r) (count j))
    (near : ∃ α : ℝ, eval j.real α = 0 ∧ 2*K*(y:ℝ)^3*|(x:ℝ)/y-α| < 1) :
    ∃ i, rows i = (x,y) ∧ s ≤ (rows i).2 ∧ (rows i).2 ≤ r := by
  have hp : 0 < count j := by
    by_contra! hz
    obtain ⟨α,ha,_⟩ := near
    exact (zero_iff hd).mp (by omega) α ha
  obtain ⟨l,hl,he⟩ := (roots_iff_pos hd).mpr hp
  revert rows
  rw [← he]
  exact fun rows ok => Signs.verify_band hl band hs hr hc rows ok near

end SFC3.Count
