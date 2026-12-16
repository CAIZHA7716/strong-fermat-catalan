import FlagBase

/-! One choice of a nearby root, including at residue characteristic
three. The gap loses exactly the valuation of 3. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x y z ω : K} {a b c d m k : ℝ} {l : Bool}

theorem some_close (h : Eqv v (x*y*z) m) (hm : 3*a<m) :
    (∃ d, a<d ∧ Eqv v x d) ∨ (∃ d, a<d ∧ Eqv v y d) ∨ (∃ d, a<d ∧ Eqv v z d) := by
  have hn := left_ne_zero_of_mul h.ne
  obtain ⟨r,hr⟩ := finite v (left_ne_zero_of_mul hn)
  obtain ⟨s,hs⟩ := finite v (right_ne_zero_of_mul hn)
  obtain ⟨t,ht⟩ := finite v (right_ne_zero_of_mul h.ne)
  have he := ((hr.mul hs).mul ht).unique h
  rcases lt_or_ge a r with h|h
  · exact Or.inl ⟨r,h,hr⟩
  rcases lt_or_ge a s with h'|h'
  · exact Or.inr (Or.inl ⟨s,h',hs⟩)
  exact Or.inr (Or.inr ⟨t,by linarith,ht⟩)

def residual (x ω : K) := 3*ω^2 + (3*ω*(x-ω)+(x-ω)^2)

theorem residual_eq (x ω : K) : (x-ω)*residual x ω=x^3-ω^3 := by
  unfold residual;ring

theorem residual_value (s : Scale v a b) (hw : Eqv v ω 0) (hd : Eqv v (x-ω) d)
    (h : b/2<d) : Eqv v (residual x ω) b := by
  have h₁ := (s.three.mul (hw.pow 2)).shift (show b+((2:ℕ):ℝ)*0=b by simp)
  have h₂ := (s.three.mul hw).mul hd
  have h₃ := hd.pow 2
  rw [Nat.cast_ofNat] at h₃
  have hb := s.hb
  exact h₁.add_ge ((h₂.ge.down (min_le_left _ (2*d))).add (h₃.ge.down (min_le_right _ _)))
    (lt_min (by linarith) (by linarith))

theorem choose_root (s : Scale v a b) (hz : z^2+z+1=0) (hm : 1+b≤m)
    (hx : Eqv v (x^3-eps l) m) :
    ∃ ω : K, ω^3=eps l ∧ Eqv v (x-ω) (m-b) ∧ Eqv v (residual x ω) b := by
  have he : (x-eps l)*(x-eps l*z)*(x-eps l*z^2)=x^3-eps l := by
    cases l
    · simp only [eps,Bool.false_eq_true,ite_false,one_mul]
      linear_combination (x-1)*(z-1-x)*hz
    · simp only [eps,ite_true,neg_mul,one_mul]
      linear_combination (x+1)*(z-1+x)*hz
  have ha := s.ha
  have hb := s.sum
  have ht := some_close (show Eqv v ((x-eps l)*(x-eps l*z)*(x-eps l*z^2)) m by rw [he];exact hx)
    (by linarith : 3*(b/2)<m)
  have near : ∃ ω : K, ω^3=eps l ∧ ∃ d, b/2<d ∧ Eqv v (x-ω) d := by
    rcases ht with h|h|h
    · exact ⟨_,eps_cube _,h⟩
    · exact ⟨_,by rw [mul_pow,eps_cube,(eisen hz).left,mul_one],h⟩
    · exact ⟨_,by rw [mul_pow,eps_cube,(eisen hz).right,mul_one],h⟩
  obtain ⟨u,hu,d,hd,hv⟩ := near
  have hq := residual_value s (root_unit v hu) hv hd
  have hc := hv.mul hq
  rw [residual_eq,hu] at hc
  have he' := hc.unique hx
  exact ⟨u,hu,hv.shift (by linarith),hq⟩

theorem recover_log (s : Scale v a b) (hw : Eqv v ω 0)
    (hω : Diff j ω (-(b/2))) (h₃ : Log j 3 (-1))
    (hc : 1≤c) (hd : Eqv v (x-ω) c) (hQ : Eqv v (residual x ω) b)
    (hk : 1≤k) (hx : Log j (x^3-ω^3) (-k)) :
    Log j (x-ω) (-k) := by
  have hb := s.hb
  have hB : b≤1 := by linarith only [s.ha,s.sum]
  have h0 : Reg j (3*ω^2) 0 := by
    have h₂ := hω.pow hw.ge (by linarith) 2
    have hv : Ge v (ω^2) 0 := (hw.pow 2).ge.down (by simp)
    have dg : Diff j 3 0 := by simpa using (diff_nat j 3).1
    exact ⟨(s.three.ge.mul hv).down (by linarith),dg.prod h₂ s.three.ge hv hb le_rfl
      le_rfl (by linarith) (by linarith)⟩
  apply Log.improve
  intro d hlt hl
  let t := min 0 (1+b+d)
  have ht : t≤0 := min_le_left _ _
  have h1 : t≤1+b+d := min_le_right _ _
  have hL : Log j (3*ω) (-1) := h₃.mul ((hω.log hw).down (by linarith)) s.three.ne hw.ne (by norm_num)
  have h₂ : Reg j (3*ω*(x-ω)) t := hl.polyTerm hd hL (s.three.mul hw)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hsq : Reg j ((x-ω)^2) t :=
    (hl.repeat_pow hd.ne (by linarith) 2).reg (hd.pow 2) (by positivity) (by norm_num;linarith)
  have hr : Reg j (residual x ω) t := (h0.down ht).add (h₂.add hsq ht) ht
  let u := min (-k) (t-b)
  have hu : u≤-k := min_le_left _ _
  have hr' : u≤t-b := min_le_right _ _
  have h' := hx.down hu
  rw [← residual_eq,mul_comm] at h'
  refine ⟨u,lt_min hlt ?_,h'.cancel ((hr.log hQ).down hr') hQ.ne hd.ne (by linarith)⟩
  exact lt_sub_iff_add_lt.mpr (lt_min (by linarith) (by linarith))

end FC.Jet
#print axioms FC.Jet.choose_root
#print axioms FC.Jet.recover_log
