import FlagChart

/-! One contact theorem for all six rational directions, all odd
primes and the dyadic branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K}
    {x z : K} {l : Bool} {a b m k : ℝ} {q : ℕ}

theorem flag_bound (j : Lift v E) (s : Scale v a b) (h3 : b=0 ∨ (b=1 ∧ a=0))
    (hz : z^2+z+1=0) (hk : 1≤k) (hm : k+b≤m)
    (hx : Eqv v (x^3-eps l) m) (hl : Log j (x^3-eps l) (-k))
    (hd : ∀ ω : K, ω^3=eps l → Diff j ω (-(b/2)))
    (hdz : Diff j z (-(b/2))) (hdw : Diff j (z^2) (-(b/2))) :
    Located j z x l (b/2+(m-b)-2*feeAt b l) (b/2+(m-b)-2*feeAt b l-k) := by
  obtain ⟨ω,hw,h,hr⟩ := choose_root s hz (by linarith) hx
  have h₃ : Log j 3 (-1) := by
    have ht : Diff j 3 0 := by simpa using (diff_nat j 3).1
    exact (ht.log s.three).down (by linarith only [s.ha,s.sum])
  rw [← hw] at hl
  have hω := hd ω hw
  have hy := recover_log s (root_unit v hw) hω h₃ (by linarith) h hr hk hl
  exact chart_from_root s h3 hz hw hdz hdw hω hk (by linarith) h hy

theorem flag_other_at (j : Lift v E) (hv : Normal v q) (h3 : q≠3)
    (hz : z^2+z+1=0) (hk : 1≤k) (hm : k≤m)
    (hx : Eqv v (x^3-eps l) m) (hl : Log j (x^3-eps l) (-k)) :
    Located j z x l m (m-k) := by
  have s := normal_at hv
  unfold At at s
  rw [ite_eq_right h3] at s
  have hd (ω : K) (ho : ω^3=eps l) : Diff j ω (-(0/2)) := by
    have hn : Eqv v ((3:ℕ):K) 0 := by simpa using s.three
    have he := eps_diff j l
    rw [← ho] at he
    have hs : Eqv v (ω^3) 0 := by rw [ho];exact eps_val _ _
    have hu := root_unit v ho
    have h := (he.log hs).root hu.ne hn (by simp)
    simpa only [sub_zero,zero_add,zero_div,neg_zero] using h.diff hu.ge
  have e := eisen hz
  have h := flag_bound j s (Or.inl rfl) hz hk (by simpa using hm) hx hl hd
    (by simpa using cube_diff j s e.left) (by simpa using cube_diff j s e.right)
  simpa [feeAt] using h

theorem flag_other (j : Lift v E) (hv : Normal v q) (h3 : q≠3)
    (hz : z^2+z+1=0) (hm : 1≤m)
    (hx : Eqv v (x^3-eps l) m) (hl : Log j (x^3-eps l) (-1)) :
    ∃ y, Flag z x l y ∧ Eqv v y m ∧ Diff j y (m-1) :=
  flag_other_at j hv h3 hz le_rfl hm hx hl

variable [CharZero K]

theorem flag_three (j : Lift v E) (hv : Normal v 3) (hz : z^2+z+1=0) (hm : 2≤m)
    (hx : Eqv v (x^3-eps l) m) (hl : Log j (x^3-eps l) (-1)) :
    ∃ y, Flag z x l y ∧ Eqv v y (m-3/2+(if l then 1 else 0)) ∧
      Diff j y (m-3/2+(if l then 1 else 0)-1) := by
  have s : Scale v 0 1 := normal_at hv
  have r := rational_law j hv Nat.prime_three
  have e := eisen hz
  have h := flag_bound j s (Or.inr ⟨rfl,rfl⟩) hz (k:=1) le_rfl (by linarith) hx hl
    (fun ω h => root_diff j hv Nat.prime_three hz h) (cube_third s e.flip r) (cube_third s e r)
  have he : 1/2+(m-1)-2*feeAt 1 l=m-3/2+(if l then 1 else 0) := by
    unfold feeAt;split <;> ring
  rw [he] at h
  exact h

end FC.Jet
#print axioms FC.Jet.flag_bound
#print axioms FC.Jet.flag_other
#print axioms FC.Jet.flag_three
