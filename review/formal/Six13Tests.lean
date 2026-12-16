import Six13Local
import PositiveGainZero
import Tests23

/-! Specialize the six-point local readings to the prescribed
spectrum. No contact, first-coefficient bound or finite height
correction is assumed as part of the reading. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.Six13
open Jet
open Six (m e₂ e₃ m_nonneg m_pow m_ge m_eq m_ne val_nat v2 v3 v2n v3n val_nonneg m_dvd e2bounds e3bounds deep_chart)

def contact (q C : ℕ) : ℝ := m q C/2+e₂ q-3*e₃ q/2
def deriv (q C : ℕ) : ℝ := m q C/2-1-3*e₃ q/2
def weight (q C : ℕ) : ℝ := (row6 13 q).wt+(m q C-13)*step6.wt

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {a b B C q n c : ℕ} {g : ℝ}

theorem active_data (hc : 13≤m q C) :
    (row6 13 q).contact+(m q C-13)*step6.contact=contact q C ∧
    (row6 13 q).deriv+(m q C-13)*step6.deriv=deriv q C ∧
    0≤contact q C ∧ deriv q C≤contact q C ∧ 0≤weight q C := by
  by_cases h₂ : q=2
  · subst q
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      norm_num [contact,deriv,weight,row6,e₂,e₃,step6] <;> linarith only [hc]
  by_cases h₃ : q=3
  · subst q
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      norm_num [contact,deriv,weight,row6,e₂,e₃,step6] <;> linarith only [hc]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    norm_num [contact,deriv,weight,row6,e₂,e₃,step6,h₂,h₃] <;> linarith only [hc]

namespace Root
variable (r : Root K a B C)

/-- If the place is inactive, either integral ratio of the actual row
may be used. At an active place the positive-contact short direction
is used at the fixed weight for the entire frequency interval. -/
def Reading (j : Lift v E) (q : ℕ) (g : ℝ) : Prop :=
  if m q C=0 then
    ∀ s, Jet.Row r.z (r.z^2) r.U s → Ge v s 0 → Zero.Reading j s Local6.f2 q g
  else
    ∀ s, Jet.Flag r.z r.U false s → Ge v s (contact q C) →
      Positive.Reading j s Local6.f2 q .short (weight q C) g

def Sample (v : Val K) (q : ℕ) (g : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (j : Lift v E), r.Reading j q g

variable [CharZero K]

theorem zero_test (hp : Input a B C) (hv : Normal v q) (hq : q.Prime)
    (hs : r.Reading j q g) (hc : m q C=0)
    (hb : m q B≠0 → 3≤m q B) (i : Fin 6) :
    Test.t6 13 q (C.factorization q) (B.factorization q) i g (r.row v) := by
  rw [Reading,ite_eq_left hc] at hs
  rw [Test.t6,ite_eq_left (m_eq hc)]
  by_cases h : m q B=0
  · rw [ite_eq_right (show ¬(q=2 ∧ B.factorization q≠0) from fun t => t.2 (m_eq h))]
    obtain ⟨s,he,hs₀,hd⟩ := r.when_unit hp hv hq j hc h
    have hz := (hs s he hs₀).neutral hq Positive.supported_f2 hs₀ hd
      (div_nonneg (e3bounds q).1 (by norm_num)) (r.row_nonneg hp hv)
    simpa [e₃,ite_div] using hz
  obtain ⟨s,he,hs₀,hd⟩ := r.when_B hp hv hq j hc (hb h)
  by_cases h2 : q=2
  · subst q
    rw [ite_eq_left (show (2:ℕ)=2 ∧ B.factorization 2≠0 from ⟨rfl,m_ne h⟩)]
    norm_num [e₂,e₃] at hd
    exact (hs s he hs₀).neutral hq Positive.supported_f2 hs₀
      (by norm_num;exact hd) (by norm_num) (r.row_two hp hv hc (hb h))
  rw [ite_eq_right (show ¬(q=2 ∧ B.factorization q≠0) from fun t => h2 t.1)]
  have he₂ : e₂ q=0 := ite_eq_right h2
  rw [he₂,mul_zero,zero_div,zero_add] at hd
  have hz := (hs s he hs₀).neutral hq Positive.supported_f2 hs₀ hd
    (div_nonneg (e3bounds q).1 (by norm_num)) (r.row_nonneg hp hv)
  simpa [e₃,ite_div] using hz

theorem active_test (hp : Input a B C) (hv : Normal v q) (hq : q.Prime)
    (hs : r.Reading j q g) (hc : 13≤m q C) (i : Fin 6) :
    Test.t6 13 q (C.factorization q) (B.factorization q) i g (r.row v) := by
  have hn : m q C≠0 := by linarith
  rw [Reading,ite_eq_right hn] at hs
  rw [Test.t6,ite_eq_right (m_ne hn)]
  obtain ⟨he,s,hf,hv',hd⟩ := r.when_C hp hv hq j hc
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := active_data hc
  have hread := hs s hf hv'.ge
  apply hread.charged (a:=row6 13 q) (b:=step6) (t:=m q C-13)
    (by exact_mod_cast hq.two_le) Positive.supported_f2 _ _ _ _ h₅ he
  · rw [h₁];exact hv'.ge
  · rw [h₂];exact hd
  · rw [h₁];exact h₃
  · rw [h₁,h₂];exact h₄

theorem local_test (hp : Input a B C) (hv : Normal v q) (hq : q.Prime)
    (hs : r.Sample v q g) (hb : m q B≠0 → 3≤m q B)
    (hc : m q C≠0 → 13≤m q C) (i : Fin 6) :
    Test.t6 13 q (C.factorization q) (B.factorization q) i g (r.row v) := by
  obtain ⟨E,f,j,h⟩ := hs
  by_cases hh : m q C=0
  · exact r.zero_test hp hv hq h hh hb i
  exact r.active_test hp hv hq h (hc hh) i

end Root
end FC.Fibre.Six13
#print axioms FC.Fibre.Six13.Root.local_test
