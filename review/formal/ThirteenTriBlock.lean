import ThirdChart
import ThirteenFlags

/-! Preserve the exact W-order in the zero case at 3. On each root the
loss parameter can be taken to be 1/2+v(W)/3. Its average is therefore
one, without having to split off the positive-square-order case. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Thirteen
open Jet
variable {K E : Type} [Field K] [Field E] [CharZero K] {v : Val K} {j : Lift v E}
    {J x z w : K} {m h d : ℝ}

def TriBlock (j : Lift v E) (z w x : K) (m d : ℝ) :=
  (m=0 → 0≤d ∧ Near v z w x ∧ InChart j z w x (1/2+d/3)) ∧
  (Eqv v (x^6-1) m ∨
     (Eqv v (x^6-1) 0 ∧ Near v z w x ∧ InChart j z w x (7/6)))

theorem tri_block (s : Scale v 0 1) (r : RationalLaw j) (p : Eisen z w)
    (hf : Poles.fibre (x^6) J) (hj : Eqv v J m) (hl : Log j J 0)
    (ha : Eqv v (1-J) (2*h)) (hh : h=0 ∨ 1≤h) (he : Log j (1-J) (-1))
    (hr : Reg j (1-J) 0) (ord : Eqv v (x^6) d) : TriBlock j z w x m d := by
  have hn : x≠0 := fun e => fibre_nonzero hf (by rw [e];norm_num)
  have ht := pow_ne_zero 3 hn
  have hf' : Poles.fibre ((x^3)^2) J := by rw [← pow_mul];exact hf
  have hy := eta_regular s ht hf' hr ha hh he
  rw [← eta_square ht hf'] at ha he
  have hv := (ha.root (by decide)).shift (show 2*h/((2:ℕ):ℝ)=h by norm_num)
  have hk := he.root hv.ne (show Eqv v ((2:ℕ):K) 0 by simpa using s.two) (by norm_num)
  rw [sub_zero] at hk
  rcases three_orders s ht hv hh with h₀|h₁|⟨h₂,h₃⟩
  · have hw : Eqv v (x^6) 0 := by rw [show x^6=(x^3)^2 by ring];exact (h₀.pow 2).shift (by simp)
    obtain ⟨hx,h9⟩ := three_unit_gap s hf hj hw
    refine ⟨fun hm => ?_,Or.inl hx⟩
    rw [hm] at hx
    rw [ord.unique hw]
    have hu := unit_regular s hw h9 hy
    have hv := one_sub_six hw hx
    refine ⟨le_rfl,near_of_unit s p hu.1 hv,?_⟩
    rw [zero_div,add_zero]
    exact chart_three s p r hu.1 hv hu.2 (by norm_num) le_rfl (by norm_num)
  · have hw : Eqv v (x^6) 2 := by
      rw [show x^6=(x^3)^2 by ring];exact (h₁.pow 2).shift (by norm_num)
    have hu := hw.root (by decide)
    have near := near_of_unit s p (hu.ge.down (by norm_num)) (hu.ge.one_sub (by norm_num))
    have hc := three_deep_chart s r p hf hj.ne hl h₁
    rw [ord.unique hw]
    refine ⟨fun _ => ⟨by norm_num,near,?_⟩,
      Or.inr ⟨(val_one v).sub_right hw.ge (by norm_num),near,hc⟩⟩
    rw [show (1:ℝ)/2+2/3=7/6 by norm_num]
    exact hc
  have hw : Eqv v (x^6) (3/2) := by
    rw [show x^6=(x^3)^2 by ring];exact (h₂.pow 2).shift (by norm_num)
  have hu := hw.root (by decide)
  have near := near_of_unit s p (hu.ge.down (by norm_num)) (hu.ge.one_sub (by norm_num))
  have hc := three_middle_chart s r p h₂ hv h₃ hk
  rw [ord.unique hw]
  refine ⟨fun _ => ⟨by norm_num,near,?_⟩,Or.inr
    ⟨(val_one v).sub_right hw.ge (by norm_num),near,hc.relax (by norm_num)⟩⟩
  rw [show (1:ℝ)/2+3/2/3=1 by norm_num]
  exact hc

end FC.Thirteen
#print axioms FC.Thirteen.tri_block
