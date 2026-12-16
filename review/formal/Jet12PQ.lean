import Jet12Charts
import Jet12Fits

/-! The five schedules differ in their weights. One estimate for an
individual mark verifies the chosen schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12 Local12 Local12.Plan PQ

def menu (p : Plan) (m : ℕ) (l : Bool) (u : ℝ) : Prop :=
  u=wt (init p) (delta p) (scale p ((m:ℝ)-start p)) l ∨
  u=wt (ram p) (delta p) (scale p ((m:ℝ)-start p)) l ∨
  u=wt (odd₇ p) (delta p) (scale p 0) l ∨
  u=wt (odd₉ p) (delta p) (scale p ((m:ℝ)-9)) l

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w x : K} {q m c : ℕ} {p : Plan} {l : Bool} {g e : ℝ}

theorem start_five (p : Plan) : 5≤start p := by cases p <;> decide

theorem Data.test_two (s : Data j (profile p) 2 m z w x (menu p m) g)
    (h : Estimate j z w x 1 2 m c l e) (hb : m=0 ∨ start p≤m)
    (hc : c=0 ∨ 5≤c) (hel : eligible p m) :
    Test.PQ.test2 p m c l g e := by
  rw [Test.PQ.test2]
  by_cases hd : p=dyadic
  · subst p
    change m=5 at hel
    subst m
    rw [ite_eq_left rfl]
    exact s.at_five (h.used (by decide))
  rw [ite_eq_right hd]
  by_cases hz : m=0
  · rw [ite_eq_left hz]
    obtain ⟨hy,he⟩ := h.idle hz
    have eq : quiet 2 c 1=h₂ c := by
      by_cases hh : c=0 <;> simp [quiet,loss,h₂,hh]
    have hl := quiet_pos 2 c (le_refl 1)
    rw [eq] at hy hl
    apply hy.read (s.cols.neutral Nat.prime_two (Positive.supported_plan p)) hl
    split
    · exact (bonus_nonneg _ _).trans he
    rw [bonus_two (by omega : 2≤c)] at he
    exact he
  rw [ite_eq_right hz]
  have hm := hb.resolve_left hz
  have hx := h.used hz
  have hs := Positive.supported_plan p
  split
  · next he =>
      exact s.charge Nat.prime_two hs hx (Or.inl rfl)
        (Fits.initial hm (by decide) (fun _ => he) l) (by norm_num)
  split
  · next h7 =>
      subst m
      exact s.charge Nat.prime_two hs hx (Or.inr (Or.inr (Or.inl rfl)))
        (Fits.seven p l) (by norm_num)
  have h₅ : 6≤m := by
    cases p <;> simp only [start,eligible] at hd hel hm <;> first | contradiction | omega
  exact s.charge Nat.prime_two hs hx (Or.inr (Or.inr (Or.inr rfl)))
    (Fits.nine p l (by omega) (by assumption)) (by norm_num)

theorem Data.test_three (s : Data j (profile p) 3 m z w x (menu p m) g)
    (h : Estimate j z w x 1 3 m c l e) (hb : m=0 ∨ start p≤m)
    (hc : p=dyadic → c=0 ∨ 7≤c) :
    Test.PQ.test3 p m c l g e := by
  rw [Test.PQ.test3]
  by_cases hz : m=0
  · rw [ite_eq_left hz]
    obtain ⟨hy,he⟩ := h.idle hz
    have eq : (if p=dyadic then (1:ℝ)/2 else h₃ c)=quiet 3 c 1 := by
      simp only [quiet,loss,show (3:ℕ)≠2 by decide,false_and,ite_false,ite_true]
      split
      · next hd =>
          rcases hc hd with h₀|h₀
          · rw [h₀];rfl
          exact (depth₃ (by omega)).symm
      rfl
    rw [eq]
    exact hy.read (s.cols.neutral Nat.prime_three (Positive.supported_plan p))
      (quiet_pos _ _ le_rfl) ((bonus_nonneg _ _).trans he)
  rw [ite_eq_right hz]
  exact s.charge Nat.prime_three (Positive.supported_plan p) (h.used hz)
    (Or.inr (Or.inl rfl)) (Fits.third (hb.resolve_left hz) l) rfl

theorem Data.test_good (s : Data j (profile p) q m z w x (menu p m) g)
    (hq : q.Prime) (h₂ : q≠2) (h₃ : q≠3)
    (h : Estimate j z w x 1 q m c l e) (hb : m=0 ∨ start p≤m) :
    Test.PQ.test0 p q m c l g e := by
  rw [Test.PQ.test0]
  by_cases hz : m=0
  · rw [ite_eq_left hz]
    obtain ⟨hy,he⟩ := h.idle hz
    have hh := hy.read (s.cols.neutral hq (Positive.supported_plan p))
      (quiet_pos _ _ le_rfl) ((bonus_nonneg _ _).trans he)
    simpa [quiet,loss,h₂,h₃] using hh
  rw [ite_eq_right hz]
  exact s.charge hq (Positive.supported_plan p) (h.used hz) (Or.inl rfl)
    (Fits.initial (hb.resolve_left hz) h₃ (fun he => (h₂ he).elim) l) (by rw [ite_eq_right h₃])

theorem Data.pq (s : Data j (profile p) q m z w x (menu p m) g)
    (hq : q.Prime) (i : PairIdx 6) (h : Estimate j z w x 1 q m c i.1 e)
    (hb : m=0 ∨ start p≤m) (hc : c=0 ∨ 5≤c)
    (hd : p=dyadic → c=0 ∨ 7≤c) (hel : q=2 → eligible p m) :
    Test.PQ.test p q m c i g e := by
  rw [Test.PQ.test]
  split
  · subst q; exact s.test_two h hb hc (hel rfl)
  split
  · subst q; exact s.test_three h hb hd
  exact s.test_good hq (by assumption) (by assumption) h hb

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.Data.pq
