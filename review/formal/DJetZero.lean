import DJetGain

/-! Zero-weight columns on D. The dyadic order-three long flag needs
only the pair (2,1), with the last slot read in isolation. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Fibre.D
open Jet Gain Six

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
  {A B C q : ℕ} {g d h : ℝ}

open FC.Zero in
theorem long_two (h : Zero.Valid d5 2 (5/2) (1/2) g) : 5/13≤g := by
  obtain ⟨_,_,hm,s,hs⟩ := h
  have ha := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d52a
    (fun _ q => s21 (by decide) q (by norm_num))
  have hb := Zero.segment s (by norm_num) (by norm_num) (by norm_num) d52b
    (fun _ q => s21 (by decide) q (by norm_num))
  have hx := combine₂ s (by norm_num) (by norm_num) ha hb hs hm
  norm_num [mass_d5,J] at hx
  linarith only [hx]

theorem zero_bound (hq : q.Prime) (hh : 0≤h)
    (hz : Zero.Valid d5 q 0 (-h) g) (he : 0≤d)
    (h2 : q=2 → h≤1 ∧ h/6≤d)
    (h3 : q=3 → h=1/2)
    (h0 : q≠2 → q≠3 → h=0) :
    lowerD q 0 0 ≤ g+d := by
  by_cases e2 : q=2
  · subst q
    have hn := h2 rfl
    have hg := Zero.d5_two hh hz
    norm_num [lowerD,FC.Uniform.rateD]
    rcases le_total h (1/2) with ht|ht
    · rw [min_eq_left ht] at hg;linarith
    · rw [min_eq_right ht] at hg;linarith
  by_cases e3 : q=3
  · subst q
    rw [h3 rfl] at hz
    have hg := Zero.d5_three (by norm_num : (0:ℝ)≤1/2) hz
    norm_num [lowerD,FC.Uniform.rateD] at hg ⊢
    linarith only [hg,he]
  rw [h0 e2 e3,neg_zero] at hz
  simpa [lowerD,FC.Uniform.rateD,e2,e3] using add_nonneg
    (Zero.no_loss (by exact_mod_cast hq.two_le) hz) he

namespace Root
variable (r : D.Root K B C)

def Neutral (j : Lift v E) (q : ℕ) (g : ℝ) : Prop := ∀ s,
  Jet.Row r.z (r.z^2) r.U s → Ge v s 0 → Zero.Reading j s d5 q g

theorem zero (hq : q.Prime) (hr : r.Neutral j q g)
    (hc : InChart j r.z (r.z^2) r.U h) (hh : 0≤h) :
    Zero.Valid d5 q 0 (-h) g := by
  obtain ⟨s,hs,hv,hd⟩ := hc
  exact (hr s hs hv).valid (by exact_mod_cast hq.two_le) Positive.supported_d5 hv hd le_rfl
    (neg_nonpos.mpr hh)

variable [CharZero K]

theorem idle (hp : D.Input A B C) (hv : Normal v q) (hq : q.Prime)
    (hb : m q B=0) (hc : m q C=0) (hr : r.Neutral j q g) :
    lowerD q (B.factorization q) (C.factorization q) ≤ g+r.row v := by
  have he := r.row_nonneg hp hv
  rw [m_eq hb,m_eq hc]
  rcases hp.aa q with ha|⟨h₂,ha⟩|ha
  · obtain ⟨hx,hy⟩ := r.units hp hv ha
    have hs := r.equal_chart hp hv hq j hb (fun _ => ha)
      (by simpa [ha] using hx) (by simpa [ha] using hy)
    rw [ha,zero_add] at hs
    have hn : 0≤e₃ q/2 := div_nonneg (e3bounds q).1 (by norm_num)
    apply zero_bound hq hn (r.zero hq hr hs hn) he
    · intro h2;subst q;norm_num [e₃];exact he
    · intro h3;subst q;norm_num [e₃]
    · intro _ h3;simp [e₃,h3]
  · subst q
    obtain ⟨hx,hy⟩ := r.half hp hv hc ha
    have hs := r.equal_chart hp hv hq j hb (by simp) (by rwa [ha]) (by rwa [ha])
    have hd := r.row_ge hv hx hy
    norm_num [ha,e₃] at hs
    apply zero_bound hq zero_le_one (r.zero hq hr hs zero_le_one) he
    · intro _;norm_num at hd ⊢;linarith only [hd]
    · norm_num
    · simp
  · have hd := r.row_deep hp hv hc ha
    have hn : 0≤2*e₂ q/3+e₃ q/2 := by linarith only [(e2bounds q).1,(e3bounds q).1]
    apply zero_bound hq hn (r.zero hq hr (r.deep hp hv hq j hc ha) hn) he
    · intro h2;subst q;norm_num [e₂,e₃] at hd ⊢;linarith only [hd]
    · intro h3;subst q;norm_num [e₂,e₃]
    · intro h2 h3;simp [e₂,e₃,h2,h3]

end Root
end FC.Fibre.D
#print axioms FC.Fibre.D.long_two
#print axioms FC.Fibre.D.Root.idle
