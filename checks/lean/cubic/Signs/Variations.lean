import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SFC3.Signs

/-- p = 0 indicates that no nonzero entry has yet been seen. -/
def changes {R : Type*} [Zero R] [Mul R] [LT R] [DecidableEq R] [DecidableLT R]
    (p : R) : List R → ℕ
  | [] => 0
  | z::zs => if z = 0 then changes p zs
             else (if p*z < 0 then 1 else 0) + changes z zs

variable {a b c k : ℝ}

theorem scale (hk : k ≠ 0) (p : ℝ) (l : List ℝ) :
    changes (k*p) (l.map (fun z => k*z)) = changes p l := by
  induction l generalizing p with
  | nil => simp [changes]
  | cons z zs ih =>
    have h : k*p*(k*z) < 0 ↔ p*z < 0 := by
      rw [show k*p*(k*z) = k^2*(p*z) by ring]
      have hs := sq_pos_of_ne_zero hk
      exact ⟨fun e => lt_of_not_ge (fun he => e.not_ge (mul_nonneg hs.le he)),
        mul_neg_of_pos_of_neg hs⟩
    simp only [List.map_cons,changes,mul_eq_zero,hk,false_or,h,ih]

theorem start (a : ℝ) (l : List ℝ) : changes 0 (a::l) = changes a l := by
  by_cases h : a = 0 <;> simp [changes,h]

theorem nonneg (ha : 0 ≤ a) {l : List ℝ} (hl : ∀ z ∈ l, 0 ≤ z) :
    changes a l = 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons z zs ih =>
    have hz := hl z (by simp)
    have ht : ∀ x ∈ zs, 0 ≤ x := fun x hx => hl x (List.mem_cons_of_mem z hx)
    simp [changes,ih ha ht,ih hz ht,not_lt.mpr (mul_nonneg ha hz)]

theorem tail_neg (ha : a < 0) (b : ℝ) : changes a [b,1] = 1 := by
  rcases lt_trichotomy b 0 with hb|rfl|hb
  · simp [changes,hb.ne,hb,not_lt.mpr (mul_pos_of_neg_of_neg ha hb).le]
  · simp [changes,ha]
  · simp [changes,hb.ne',hb.not_gt,mul_neg_of_neg_of_pos ha hb]

theorem one_change (ha : a ≤ 0) (hz : a = 0 → b < 0) (hs : 0 ≤ b → 0 < c) :
    changes 0 [a,b,c,1] = 1 := by
  rw [start]
  rcases lt_trichotomy b 0 with hb|rfl|hb
  · rw [changes,ite_eq_right hb.ne,ite_eq_right (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos ha hb.le)),
      zero_add,tail_neg hb]
  · have hx : a < 0 := lt_of_le_of_ne ha (fun e => (lt_irrefl _) (hz e))
    rw [changes,ite_eq_left rfl,tail_neg hx]
  · have hx : a < 0 := lt_of_le_of_ne ha (fun e => hb.not_gt (hz e))
    have hc := hs hb.le
    simp [changes,hb.ne',hc.ne',hc.not_gt,mul_neg_of_neg_of_pos hx hb,
      not_lt.mpr (mul_pos hb hc).le]

theorem two_changes (ha : 0 ≤ a) (hz : a = 0 → 0 < b) (hs : 0 ≤ b → c < 0) :
    changes 0 [a,b,c,1] = 2 := by
  rw [start]
  rcases lt_trichotomy b 0 with hb|rfl|hb
  · have hx : 0 < a := lt_of_le_of_ne ha (fun e => hb.not_gt (hz e.symm))
    rw [changes,ite_eq_right hb.ne,ite_eq_left (mul_neg_of_pos_of_neg hx hb),tail_neg hb]
  · have hx : 0 < a := lt_of_le_of_ne ha (fun e => (lt_irrefl _) (hz e.symm))
    have hc := hs le_rfl
    simp [changes,hc.ne,hc,mul_neg_of_pos_of_neg hx hc]
  · have hc := hs hb.le
    simp [changes,hb.ne',hc.ne,hc,not_lt.mpr (mul_nonneg ha hb.le),mul_neg_of_pos_of_neg hb hc]

noncomputable def neg (z : ℝ) : ℕ := if z < 0 then 1 else 0

theorem two_roots (hab : b < a) :
    changes 0 [a*b,a+b,1] = neg a + neg b := by
  by_cases hb : 0 ≤ b
  · have ha := hb.trans_lt hab
    rw [nonneg le_rfl (by simp [mul_nonneg ha.le hb,add_nonneg ha.le hb])]
    simp [neg,ha.not_gt,hb.not_gt]
  have hb' := lt_of_not_ge hb
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · have hp := mul_pos_of_neg_of_neg ha hb'
    have hs := add_neg ha hb'
    rw [start]
    simp [neg,changes,ha,hb',hs.ne,hs,mul_neg_of_pos_of_neg hp hs]
  · simp [neg,changes,hb',hb'.ne]
  · rw [start,tail_neg (mul_neg_of_pos_of_neg ha hb')]
    simp [neg,ha.not_gt,hb']

theorem three_roots (hab : b < a) (hbc : c < b) :
    changes 0 [a*b*c,a*b+b*c+c*a,a+b+c,1] = neg a + neg b + neg c := by
  by_cases hc : 0 ≤ c
  · have hb := hc.trans_lt hbc
    have ha := hb.trans hab
    have hp : 0 ≤ a*b*c := by positivity
    have hq : 0 ≤ a*b+b*c+c*a := by positivity
    have hs : 0 ≤ a+b+c := by positivity
    rw [nonneg le_rfl (by simp [hp,hq,hs])]
    simp [neg,ha.not_gt,hb.not_gt,hc.not_gt]
  have hc' := lt_of_not_ge hc
  by_cases ha : a < 0
  · have hb := hab.trans ha
    have hp := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha hb) hc'
    have hq := add_pos (add_pos (mul_pos_of_neg_of_neg ha hb) (mul_pos_of_neg_of_neg hb hc'))
      (mul_pos_of_neg_of_neg hc' ha)
    have hs := add_neg (add_neg ha hb) hc'
    rw [start]
    simp [neg,changes,ha,hb,hc',hq.ne',hs.ne,hs,mul_neg_of_neg_of_pos hp hq,
      mul_neg_of_pos_of_neg hq hs]
  by_cases hb : b < 0
  · simp only [neg,ite_eq_left hb,ite_eq_left hc',ite_eq_right ha]
    apply two_changes
    · rw [mul_assoc]; exact mul_nonneg (le_of_not_gt ha) (mul_pos_of_neg_of_neg hb hc').le
    · intro hz
      have he : a = 0 := by simpa [mul_eq_zero,hb.ne,hc'.ne] using hz
      simpa [he] using mul_pos_of_neg_of_neg hb hc'
    · intro hq
      by_contra! hs
      have hm := mul_nonpos_of_nonneg_of_nonpos hs (add_neg hb hc').le
      linarith only [hm,hq,sq_nonneg b,sq_nonneg c,mul_pos_of_neg_of_neg hb hc']
  · have hb' := le_of_not_gt hb
    have ha' := hb'.trans_lt hab
    simp only [neg,ite_eq_right ha,ite_eq_right hb,ite_eq_left hc']
    apply one_change
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha'.le hb') hc'.le
    · intro hz
      have he : b = 0 := by simpa [mul_eq_zero,ha'.ne',hc'.ne] using hz
      simpa [he] using mul_neg_of_neg_of_pos hc' ha'
    · intro hq
      by_contra! hs
      have hm := mul_nonpos_of_nonpos_of_nonneg hs (add_nonneg ha'.le hb')
      linarith only [hm,hq,sq_pos_of_pos ha',sq_nonneg b,mul_nonneg ha'.le hb']

end SFC3.Signs
