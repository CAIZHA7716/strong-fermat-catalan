import Dual24Patterns

/-! Joint estimates at weight zero for the two primes dividing 6.
The fourth dyadic segment is empty, since the two upper slots
meet only on a set of measure zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Thirteen.Dual
open Jet Fibre.ATG.Local FC.Positive Set

variable {A E : Type} [CommRing A] [Field E] [IsDomain A] {v : Val E} {d : ℝ}

def debitTwo (d : ℝ) :=
  (1-d)/2*(1-10/11) + (1-3*d/2)*(10/11-8/11) + (1/2-d)*(8/11-1/2)

section
variable {p : Period A 2 v} {r : Chart p} {t : Template 2}

theorem amount_two (hq : Nat.Prime 2) (hv : Eqv v ((2:ℕ):E) 1) (ht : r.Represents t)
    (hy : Ge v r.Y 0) (hd : Ge v r.D (-d)) (hh : 3/2≤d) :
    debitTwo d ≤ (t.column spectrum).amount 0 := by
  have hi := t.integrable Dual.supported hq (w:=0) le_rfl
  have h : Zone r 0 0 := ⟨hq,hv,le_rfl,by norm_num,by norm_num,hy⟩
  have wh : Window 0 d ((0:ℚ):ℝ) := by
    constructor <;> push_cast <;> linarith
  have hb : debitTwo d =
      affineBand13 1 (11/10) 0 ((1-d)/2) +
      affineBand13 (11/10) (11/8) 0 (1-3*d/2) +
      affineBand13 (11/8) 2 0 (1/2-d) +
      affineBand13 2 ((2:ℕ):ℝ) 0 0 := by
    norm_num [debitTwo,affineBand13]
  rw [hb,Column.amount]
  apply integral_four hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro z hz
    rw [zero_mul,zero_add,at_zero t le_rfl
      ⟨hz.1,hz.2.trans (by norm_num)⟩ (pattern2120 hz)]
    simpa only [Rat.cast_zero,add_zero] using h.dyadic120 ht hd wh
  · intro z hz
    rw [zero_mul,zero_add,at_zero t le_rfl
      ⟨(by norm_num : (1:ℝ)≤11/10).trans hz.1,hz.2.trans (by norm_num)⟩ (pattern2220 hz)]
    exact h.dyadic220 ht hd wh
  · intro z hz
    rw [zero_mul,zero_add,at_zero t le_rfl
      ⟨(by norm_num : (1:ℝ)≤11/8).trans hz.1,hz.2.trans_le (by norm_num)⟩ (pattern2210 hz)]
    simpa only [Rat.cast_zero,zero_div,add_zero] using h.dyadic210 ht hd wh
  · intro z hz
    norm_num at hz


end

def debitThree : ℝ := -1/6*(10/11-3/4)-1/2*(3/4-4/11)

section
variable {p : Period A 3 v} {r : Chart p} {t : Template 3}

theorem amount_three (hq : Nat.Prime 3) (hv : Eqv v ((3:ℕ):E) 1) (ht : r.Represents t)
    (hy : Ge v r.Y (1/2)) (hd : Ge v r.D (-(1/2))) :
    debitThree ≤ (t.column spectrum).amount 0 := by
  have hi := t.integrable Dual.supported hq (w:=0) le_rfl
  have h : Zone r 0 (1/2) := ⟨hq,hv,le_rfl,by norm_num,by norm_num,hy⟩
  have hb : debitThree =
      affineBand13 1 (11/10) 0 0 +
      affineBand13 (11/10) (4/3) 0 (1/3-1/2) +
      affineBand13 (4/3) (11/4) 0 (-(1/2)) +
      affineBand13 (11/4) ((3:ℕ):ℝ) 0 0 := by
    norm_num [debitThree,affineBand13]
  rw [hb,Column.amount]
  apply integral_four hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro z hz
    rw [zero_mul,zero_add,at_zero t (by decide)
      ⟨hz.1,hz.2.trans (by norm_num)⟩ (pattern3110 hz)]
    exact le_trans (by norm_num) (h.triadic110 ht)
  · intro z hz
    rw [zero_mul,zero_add,at_zero t (by decide)
      ⟨(by norm_num : (1:ℝ)≤11/10).trans hz.1,hz.2.trans (by norm_num)⟩ (pattern3210 hz)]
    exact h.triadic210 ht hd le_rfl
  · intro z hz
    rw [zero_mul,zero_add,at_zero t (by decide)
      ⟨(by norm_num : (1:ℝ)≤4/3).trans hz.1,hz.2.trans (by norm_num)⟩ (pattern3200 hz)]
    exact h.triadic200 ht hd le_rfl
  · intro z hz
    rw [zero_mul,zero_add,at_zero t (by decide)
      ⟨(by norm_num : (1:ℝ)≤11/4).trans hz.1,hz.2⟩ (pattern3100 hz)]
    have hh := h.low ht (M:=(1,0,0)) (by decide) (by decide)
    norm_num [score,Finset.sum_range_succ,full] at hh ⊢
    exact hh

end
end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.amount_two
#print axioms FC.Thirteen.Dual.amount_three
