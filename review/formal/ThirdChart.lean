import ThirdMiddle
import ThirdDeep
import Orient24

/-! Conversion to the actual projective coordinates. At v(T)=3/4
the cost bound is 1. At v(T)=1 only 7/6 is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {J x z w : K} {m h d : ℝ}

theorem InChart.relax (hy : InChart j z w x h) (hh : h≤d) : InChart j z w x d := by
  obtain ⟨u,hu,hv,hd⟩ := hy
  exact ⟨u,hu,hv,hd.down (by linarith)⟩

variable [CharZero K]

theorem three_middle_chart (s : Scale v 0 1) (r : RationalLaw j) (p : Eisen z w)
    (ht : Eqv v (x^3) (3/4)) (he : Eqv v (eta (x^3)) h)
    (hh : 1≤h) (hl : Log j (eta (x^3)) (-1)) :
    InChart j z w x 1 := by
  have hu : Eqv v x (1/4) := (ht.root (by decide)).shift (by norm_num)
  have hn : Eqv v ((3:ℕ):K) 1 := by simpa using s.three
  have hd := (middle_log s r ht he hh hl).root hu.ne hn (by norm_num)
  exact chart_pos (q:=3) s r p hu (by norm_num) hd (by norm_num) (by norm_num)

theorem three_deep_chart (s : Scale v 0 1) (r : RationalLaw j) (p : Eisen z w)
    (hf : Poles.fibre (x^6) J) (hj : J≠0) (hl : Log j J 0)
    (ht : Eqv v (x^3) 1) : InChart j z w x (7/6) := by
  have hw : Eqv v (x^6) 2 := by rw [show x^6=(x^3)^2 by ring];exact (ht.pow 2).shift (by norm_num)
  have hu := hw.root (by decide)
  rw [Nat.cast_ofNat] at hu
  have hd := (deep_three_log s r hw hf hj hl).root hu.ne s.six (by norm_num)
  exact chart_pos (q:=3) s r p hu (by norm_num) hd (by norm_num) (by norm_num)

def ThreeBlock (j : Lift v E) (z w x : K) (m : ℝ) :=
  (Eqv v (x^6-1) m ∧ (m=0 → InChart j z w x (1/2))) ∨
  (Eqv v (x^6-1) 0 ∧ InChart j z w x (7/6))

theorem three_block (s : Scale v 0 1) (r : RationalLaw j) (p : Eisen z w)
    (hf : Poles.fibre (x^6) J) (hj : Eqv v J m) (hl : Log j J 0)
    (ha : Eqv v (1-J) (2*h)) (hh : h=0 ∨ 1≤h) (he : Log j (1-J) (-1))
    (hr : Reg j (1-J) 0) : ThreeBlock j z w x m := by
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
    refine Or.inl ⟨hx,fun hm => ?_⟩
    rw [hm] at hx
    have hu := unit_regular s hw h9 hy
    exact chart_three s p r hu.1 (one_sub_six hw hx) hu.2 (by norm_num) le_rfl (by norm_num)
  · have hw : Eqv v (x^6) 2 := by rw [show x^6=(x^3)^2 by ring];exact (h₁.pow 2).shift (by norm_num)
    exact Or.inr ⟨(val_one v).sub_right hw.ge (by norm_num),three_deep_chart s r p hf hj.ne hl h₁⟩
  have hw : Eqv v (x^6) (3/2) := by rw [show x^6=(x^3)^2 by ring];exact (h₂.pow 2).shift (by norm_num)
  exact Or.inr ⟨(val_one v).sub_right hw.ge (by norm_num),
    (three_middle_chart s r p h₂ hv h₃ hk).relax (by norm_num)⟩

end FC.Jet
#print axioms FC.Jet.three_middle_chart
#print axioms FC.Jet.three_deep_chart
#print axioms FC.Jet.three_block
