import Dual24LocalGap
import ThirdMiddle
import ThirdDeep

/-! Integral charts away from a pole at odd primes. In each chart
the cube root is integral and its reduction is different from one.
The derivative of the cube root costs at most v(3). -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Dual24Local
open Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {J T U : K} {b m h : ℝ}

def IntegralSide (j : Lift v E) (U : K) (b : ℝ) :=
  Reg j U (-b) ∧ Eqv v (1-U) 0

def EitherSide (j : Lift v E) (U : K) (b : ℝ) :=
  IntegralSide j U b ∨ (U≠0 ∧ IntegralSide j U⁻¹ b)

theorem cube_gap_unit (hu : Eqv v U 0) (hx : Eqv v (1-U^3) 0) :
    Eqv v (1-U) 0 := by
  have ha := (val_one v).ge.sub hu.ge
  by_contra h
  obtain ⟨d,hd,he⟩ := Eqv.of_ge ha h
  have hp := he.mul ((((hu.ge.pow 2).down (show 0≤((2:ℕ):ℝ)*0 by simp)).add hu.ge).add
    (val_one v).ge)
  rw [show (1-U)*(U^2+U+1)=1-U^3 by ring] at hp
  linarith only [hd,hp.bound hx]

theorem odd_unit (s : Scale v 0 b) (hX : U^3*(T+1)=T-1)
    (hw : Eqv v (T^2-1) 0) (ht : Reg j T 0) : IntegralSide j U b := by
  obtain ⟨hm,hp⟩ := sign_shallow hw s.two (by norm_num)
  norm_num at hm hp
  have hv : Eqv v (U^3) 0 := by rw [fraction hX hp.ne];exact (hm.div hp).shift (by norm_num)
  have hu := hv.unit_root (by decide)
  have hx : Eqv v (1-U^3) 0 := by
    rw [show 1-U^3=2/(T+1) by
      apply (eq_div_iff hp.ne).mpr
      linear_combination -hX]
    exact (s.two.div hp).shift (by norm_num)
  have hd : Diff j (U^3) 0 := by
    rw [fraction hX hp.ne]
    exact (ht.sub (reg_one j le_rfl) le_rfl).2.unitDiv
      (ht.add (reg_one j le_rfl) le_rfl).2 hm.ge hp le_rfl
  have hl := (hd.log hv).root hu.ne (show Eqv v ((3:ℕ):K) b by simpa using s.three) (by norm_num)
  exact ⟨hl.reg hu le_rfl (by linarith),cube_gap_unit hu hx⟩

theorem odd_positive (hu : Eqv v U ((m-2*0)/3)) (hm : 3≤m) (hl : Log j U (-1-b)) :
    IntegralSide j U b :=
  ⟨hl.reg hu (by linarith) (by linarith),hu.ge.one_sub (by linarith)⟩

variable [CharZero K]

theorem odd_deep (s : Scale v 0 b) (r : RationalLaw j)
    (hf : Poles.fibre (T^2) J) (hX : U^3*(T+1)=T-1) (hj : Eqv v J m)
    (hm : 3≤m) (hl : Log j J (-1)) (hw : Eqv v (T^2-1) m) :
    EitherSide j U b := by
  have hd := deep_gap s r hf hj hl hw (by linarith)
  rcases deep_cubic s r hX hw (by linarith) hd with ⟨hu,he⟩|⟨hu,he⟩
  · exact Or.inl (odd_positive hu hm he)
  exact Or.inr ⟨by simpa using hu.inv.ne,odd_positive hu hm he⟩

theorem three_integral (s : Scale v 0 1) (r : RationalLaw j)
    (hf : Poles.fibre (T^2) J) (hX : U^3*(T+1)=T-1) (hj : Eqv v J m)
    (hm : m=0 ∨ 3≤m) (hl : Log j J 0)
    (ha : Eqv v (1-J) (2*h)) (hh : h=0 ∨ 1≤h) (he : Log j (1-J) (-1))
    (hr : Reg j (1-J) 0) : EitherSide j U 1 := by
  have ht := square_ne hf
  have hy := eta_regular s ht hf hr ha hh he
  rw [← eta_square ht hf] at ha he
  have hv := (ha.root (by decide)).shift (show 2*h/((2:ℕ):ℝ)=h by norm_num)
  have hk := he.root hv.ne (show Eqv v ((2:ℕ):K) 0 by simpa using s.two) (by norm_num)
  rw [sub_zero] at hk
  rcases three_orders s ht hv hh with h₀|h₁|⟨h₂,h₃⟩
  · have hw : Eqv v (T^2) 0 := (h₀.pow 2).shift (by simp)
    obtain ⟨hx,h9⟩ := three_unit_gap s hf hj hw
    rcases hm with h|h
    · rw [h] at hx
      exact Or.inl (odd_unit s hX hx ((eta_implicit h₀ h9 hy).reg h₀ le_rfl (by simp)))
    exact odd_deep s r hf hX hj h (hl.down (by norm_num)) hx
  · have hw : Eqv v (T^2) 2 := (h₁.pow 2).shift (by norm_num)
    have hd := (deep_three_log s r hw hf hj.ne hl).root ht
      (show Eqv v ((2:ℕ):K) 0 by simpa using s.two) (by norm_num)
    exact Or.inl (odd_unit s hX ((val_one v).sub_right hw.ge (by norm_num))
      (hd.reg h₁ (by norm_num) (by norm_num)))
  have hw : Eqv v (T^2) (3/2) := (h₂.pow 2).shift (by norm_num)
  have hd := middle_log s r h₂ hv h₃ hk
  exact Or.inl (odd_unit s hX ((val_one v).sub_right hw.ge (by norm_num))
    (hd.reg h₂ (by norm_num) (by norm_num)))

theorem other_integral (s : Scale v 0 0) (r : RationalLaw j)
    (hf : Poles.fibre (T^2) J) (hX : U^3*(T+1)=T-1) (hj : Eqv v J m)
    (hm : m=0 ∨ 3≤m) (hl : Log j J (-1))
    (ha : Eqv v (1-J) (2*h)) (hh : h=0 ∨ 1≤h) (he : Log j (1-J) (-1))
    (hr : Reg j (1-J) 0) : EitherSide j U 0 := by
  have hn : 0≤m := by rcases hm with h|h <;> linarith
  have hw := fibre_unit s hf hj hn
  have ht := hw.unit_root (by decide)
  have hy := eta_regular s ht.ne hf hr ha hh he
  rcases good_orders s hf hj hn with ⟨hx,h9⟩|⟨hx,h9⟩
  · rcases hm with h|h
    · rw [h] at hx
      exact Or.inl (odd_unit s hX hx ((eta_implicit ht h9 hy).reg ht le_rfl (by simp)))
    exact odd_deep s r hf hX hj h hl hx
  rcases hm with h|h
  · rw [h,zero_div] at h9
    exact Or.inl (odd_unit s hX hx ((eta_implicit ht h9 hy).reg ht le_rfl (by simp)))
  have hd := nine_log s hf hj hn hl hx h9 (by linarith)
  have h₉ : Reg j 9 0 := by simpa using reg_nat j 9 le_rfl
  have hr' := h₉.sub (hd.reg h9 (by linarith) (by linarith)) le_rfl
  rw [sub_sub_cancel] at hr'
  exact Or.inl (odd_unit s hX hx ⟨ht.ge,
    hr'.2.pull_unit hw (by simpa using s.two) (by decide) le_rfl⟩)

end FC.Dual24Local
#print axioms FC.Dual24Local.three_integral
#print axioms FC.Dual24Local.other_integral
