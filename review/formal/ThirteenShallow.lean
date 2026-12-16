import DyadicAll
import ThirteenChoice

/-! Shallow dyadic contacts need a short flag. In the Eisenstein
coordinates A=1-x, B=z-z²x the three possible numerators are A,
B and A+B, and their product equals x³-1. This treats both
shallow cases without distinguishing the two signs of x³. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Thirteen
open Jet Fibre
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w x A B : K} {c d g : ℝ} {m : ℕ}

theorem small_gap (h₂ : Eqv v 2 1) (hc : c≤1) (h : Ge v (x^6-1) (2*c)) :
    Ge v (x^3-1) c := by
  by_cases he : x^3-1=0
  · rw [he];exact Ge.zero v _
  obtain ⟨a,ha⟩ := Jet.finite v he
  rcases le_or_gt c a with hl|hl
  · exact ha.ge.down hl
  have hh := ha.add_ge h₂.ge (hl.trans_le hc)
  rw [show x^3-1+2=x^3+1 by ring] at hh
  have ht := ha.mul hh
  rw [show (x^3-1)*(x^3+1)=x^6-1 by ring] at ht
  linarith only [h.bound ht,hl]

theorem gap_product (hz : z^2+z+1=0) (x : K) :
    (1-x)*(z-z^2*x)*(1-x+(z-z^2*x))=x^3-1 := by
  linear_combination ((1-x)*(x^2*z^2-(x^2+2*x)*z+1+x+x^2))*hz

theorem short_div (hA : Ge v A c) (hB : Eqv v B 0)
    (a : Diff j A d) (b : Diff j B d) (hc : 0≤c) (hd : d≤0) :
    ∃ y, y*B= -A ∧ Ge v y c ∧ Diff j y d := by
  refine ⟨-A/B,div_mul_cancel₀ _ hB.ne,?_,
    (a.neg (hA.down hc) hd).unitDiv b (hA.neg.down hc) hB hd⟩
  rw [div_eq_mul_inv]
  exact (hA.neg.mul hB.inv.ge).down (by simp)

theorem short_flag [CharZero K] (s : Scale v 1 0) (p : Eisen z w) (hx : Ge v x 0)
    (dh : Diff j x d) (hc : 0≤c) (hc' : c≤1) (hd : d≤0)
    (h : Ge v (x^6-1) (2*c)) :
    ∃ y, Flag z x false y ∧ Ge v y c ∧ Diff j y d := by
  let A := 1-x
  let B := z-z^2*x
  have hz := p.canonical.1
  have e := eisen hz
  have hw := cube_unit v e.right
  have hz' := cube_unit v e.left
  have hr := e.rho s
  rw [zero_div] at hr
  have hA : Ge v A 0 := (val_one v).ge.sub hx
  have hB' : Ge v (z^2*x) 0 := (hw.ge.mul hx).down (by norm_num)
  have hB : Ge v B 0 := hz'.ge.sub hB'
  have dA : Diff j A d := ((diff_one j).down hd).sub dh (val_one v).ge hx hd
  have dB : Diff j B d := ((cube_diff j s e.left).down hd).sub
    (((cube_diff j s e.right).down hd).mul dh hw.ge hx hd) hz'.ge hB' hd
  have hg : Ge v (A*B*(A+B)) c := by
    unfold A B
    rw [gap_product hz]
    exact small_gap s.two hc' h
  by_cases ha : Eqv v A 0
  · by_cases hb : Eqv v B 0
    · have hm := (hg.cancel (ha.mul hb)).down (show c≤c-(0+0) by norm_num)
      obtain ⟨y,hy,hv,dt⟩ := short_div hm ha (dA.add dB hA hB hd) dA hc hd
      refine ⟨y,Or.inr (Or.inl ⟨ha.ne,?_⟩),hv,dt⟩
      change y*A= -1*A-B
      rw [hy];ring
    obtain ⟨r,hr',he⟩ := Eqv.of_ge hB hb
    have ht := ha.add_ge he hr'
    rw [show A*B*(A+B)=A*(A+B)*B by ring] at hg
    have hm := (hg.cancel (ha.mul ht)).down (show c≤c-(0+0) by norm_num)
    obtain ⟨y,hy,hv,dt⟩ := short_div hm ha dB dA hc hd
    exact ⟨y,Or.inr (Or.inr ⟨ha.ne,by simpa [A,B] using hy⟩),hv,dt⟩
  obtain ⟨r,hr',he⟩ := Eqv.of_ge hA ha
  have hb : Eqv v B 0 := by
    have H := hr.add_ge (hw.ge.mul he) (by linarith)
    rwa [show z-z^2+z^2*A=B by unfold A B;ring] at H
  have ht : Eqv v (A+B) 0 := by rw [add_comm];exact hb.add_ge he hr'
  rw [show A*B*(A+B)=B*(A+B)*A by ring] at hg
  have hm := (hg.cancel (hb.mul ht)).down (show c≤c-(0+0) by norm_num)
  obtain ⟨y,hy,hv,dt⟩ := short_div hm hb dA dB hc hd
  exact ⟨y,Or.inl ⟨hb.ne,by simpa [A,B] using hy⟩,hv,dt⟩

end FC.Thirteen
#print axioms FC.Thirteen.short_flag
