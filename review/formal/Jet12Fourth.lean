import Jet12FourthRows
import Jet12Charts

/-! The very same pair ordering as for the larger two powers also
works for the split fourth-power equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12 Local12.Plan PQ
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w x : K} {q m n c : ℕ} {g e : ℝ}

theorem Data.fourth (s : Data j Gain.f q m z w x (fourthMenu n m) g)
    (hq : q.Prime) (i : PairIdx 6) (h : Estimate j z w x (3/2) q m c i.1 e)
    (hn : 6≤n) (hb : Quartic.WideOrder n q m) (hc : Quartic.WideOrder n q c) :
    Test.t4 n q m c i g e := by
  have hs := Positive.supported_f
  unfold Quartic.WideOrder at hb hc
  unfold Test.t4
  dsimp only
  by_cases h₂ : q=2
  · subst q
    rw [ite_eq_left rfl]
    by_cases hm : m=0
    · rw [ite_eq_left hm]
      obtain ⟨hy,he⟩ := h.idle hm
      have eq : quiet 2 c (3/2)=Quartic.h₂ c := by
        by_cases hh : c=0 <;> simp [quiet,loss,Quartic.h₂,hh]
      have hl := quiet_pos 2 c (by norm_num : (1:ℝ)≤3/2)
      rw [eq] at hy hl
      exact hy.read (s.cols.neutral hq hs) hl ((bonus_nonneg _ _).trans he)
    rw [ite_eq_right hm]
    have hx := h.used hm
    by_cases h₄ : m=4
    · subst m;rw [ite_eq_left rfl]
      exact s.charge hq hs hx (Or.inl rfl) (Fits.four _) (by norm_num)
    rw [ite_eq_right h₄]
    exact s.charge hq hs hx (Or.inr (Or.inl rfl)) (Fits.reduced (by omega) _) (by norm_num)
  rw [ite_eq_right h₂]
  by_cases hm : m=0
  · rw [ite_eq_left hm]
    obtain ⟨hy,he⟩ := h.idle hm
    have e0 := (bonus_nonneg _ _).trans he
    by_cases h₃ : q=3
    · subst q
      rw [ite_eq_left rfl]
      have eq : quiet 3 c (3/2)=1/2 := by
        simp only [quiet,loss,h₂,false_and,ite_false,ite_true]
        by_cases hz : c=0
        · rw [hz];rfl
        exact Local12.depth₃ (by omega)
      rw [eq] at hy
      exact hy.read (s.cols.neutral hq hs) (by norm_num) e0
    rw [ite_eq_right h₃]
    have eq : quiet q c (3/2)=0 := by
      simp only [quiet,loss,h₂,h₃,false_and,ite_false]
      split
      · rfl
      have hh : 6≤(c:ℝ) := by exact_mod_cast (by omega : 6≤c)
      exact max_eq_left (by linarith)
    rw [eq] at hy
    exact hy.read (s.cols.neutral hq hs) le_rfl e0
  rw [ite_eq_right hm]
  have hx := h.used hm
  by_cases hn' : n=6
  · subst n;rw [ite_eq_left rfl]
    have hm' : Local12.start six≤m := by change 6≤m;omega
    by_cases h₃ : q=3
    · subst q;rw [ite_eq_left rfl]
      exact s.charge hq hs hx (Or.inr (Or.inr (Or.inl rfl))) (Fits.third hm' _) rfl
    rw [ite_eq_right h₃]
    exact s.charge hq hs hx (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (Fits.initial hm' h₃ (fun h => (h₂ h).elim) _) (by rw [ite_eq_right h₃])
  rw [ite_eq_right hn']
  have he : Quartic.depth n=7 := by simp [Quartic.depth,hn']
  have hm' : 7≤m := by omega
  by_cases h₃ : q=3
  · subst q;rw [ite_eq_left rfl]
    apply s.charge hq hs hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _ rfl
    rw [he,Nat.cast_ofNat];exact Fits.fourth_three hm' _
  rw [ite_eq_right h₃]
  apply s.charge hq hs hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _
    (by rw [ite_eq_right h₃])
  rw [he,Nat.cast_ofNat];exact Fits.fourth_good h₂ h₃ hm' _

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.Data.fourth
