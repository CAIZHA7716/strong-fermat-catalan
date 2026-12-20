import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SFC3.Signs
noncomputable section

def tally (P : ℝ → Prop) [DecidablePred P] : List ℝ → ℕ
  | [] => 0
  | x::xs => (if P x then 1 else 0) + tally P xs

variable {l : List ℝ} {t : ℝ}

theorem tally_le (P : ℝ → Prop) [DecidablePred P] (l : List ℝ) :
    tally P l ≤ l.length := by
  induction l with
  | nil => simp [tally]
  | cons x xs ih => simp only [tally,List.length_cons]; split <;> omega

theorem tally_all (P : ℝ → Prop) [DecidablePred P] (h : ∀ x ∈ l, P x) :
    tally P l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp [tally,ha,hl,add_comm]

theorem threshold (P : ℝ → Prop) [DecidablePred P]
    (up : ∀ x y, x < y → P x → P y) (hl : l.Pairwise (· < ·))
    (i : ℕ) (hi : i < l.length) : l.length-i ≤ tally P l ↔ P l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨ha,hp⟩ := List.pairwise_cons.mp hl
    by_cases e : P a
    · have hall : ∀ x ∈ a::l, P x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact e
        · exact up a x (ha x hx) e
      rw [tally_all P hall]
      exact iff_of_true (Nat.sub_le _ _) (hall _ (List.getElem_mem _))
    · cases i with
      | zero =>
        have ht := tally_le P l
        simp only [List.length_cons,Nat.sub_zero,tally,ite_eq_right e,zero_add,List.getElem_cons_zero]
        exact iff_of_false (by omega) e
      | succ i =>
        have hi' : i < l.length := by simpa using hi
        simpa only [List.length_cons,Nat.succ_sub_succ_eq_sub,tally,ite_eq_right e,zero_add,
          List.getElem_cons_succ] using ih hp i hi'

def above (l : List ℝ) (t : ℝ) := tally (fun z => t < z) l
def equal (l : List ℝ) (t : ℝ) : ℕ := if t ∈ l then 1 else 0

theorem plus_equal (hl : l.Pairwise (· < ·)) (t : ℝ) :
    above l t + equal l t = tally (fun z => t ≤ z) l := by
  unfold above equal
  induction l with
  | nil => simp [tally]
  | cons a l ih =>
    obtain ⟨ha,hp⟩ := List.pairwise_cons.mp hl
    have ht := ih hp
    rcases lt_trichotomy t a with h|rfl|h
    · simp [tally,h,h.le,h.ne,add_assoc,ht]
    · have hn : t ∉ l := fun hm => (lt_irrefl _) (ha t hm)
      simp [hn] at ht
      simp [tally,ht,add_comm]
    · simp [tally,h.not_gt,h.not_ge,h.ne',ht]

theorem lower_rank (hl : l.Pairwise (· < ·)) (i : ℕ) (hi : i < l.length) (t : ℝ) :
    l.length-i ≤ above l t + equal l t ↔ t ≤ l[i] := by
  rw [plus_equal hl]
  exact threshold (fun z => t ≤ z) (fun _ _ h e => e.trans h.le) hl i hi

theorem upper_rank (hl : l.Pairwise (· < ·)) (i : ℕ) (hi : i < l.length) (t : ℝ) :
    above l t < l.length-i ↔ l[i] ≤ t := by
  rw [← not_le,above,threshold (fun z => t < z) (fun _ _ h e => e.trans h) hl,not_lt]

end
end SFC3.Signs
