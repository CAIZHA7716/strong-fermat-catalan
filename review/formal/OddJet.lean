import EtaUnit
import BlockOrder

/-! The three blocks near 9 at good primes require no splitting
field calculation. A positive order of 9−W improves any logarithmic
bound below −1 by the order of 9−W, up to the target. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {W J x : K} {m d b : ℝ}

theorem good_orders (s : Scale v 0 0) (hf : Poles.fibre W J)
    (hj : Eqv v J m) (hm : 0≤m) :
    (Eqv v (W-1) m ∧ Eqv v (9-W) 0) ∨
    (Eqv v (W-1) 0 ∧ Eqv v (9-W) (m/3)) := by
  have hw := fibre_unit s hf hj hm
  obtain ⟨r,t,hr,ht,he,hs⟩ := centre_data s hf hj hw
  have h₀ : 0≤r := (hw.ge.sub (val_one v).ge).bound hr
  rcases hs with h|h|h
  · exact Or.inl ⟨hr.shift (by linarith),ht.shift (by linarith)⟩
  · exact Or.inr ⟨hr.shift (by linarith),ht.shift (by linarith)⟩
  · exact Or.inl ⟨hr.shift (by linarith),ht.shift (by linarith)⟩

theorem nine_log (s : Scale v 0 0) (hf : Poles.fibre W J)
    (hj : Eqv v J m) (hm : 0≤m) (hl : Log j J (-1))
    (hx : Eqv v (W-1) 0) (hy : Eqv v (9-W) d) (hd : 0<d) :
    Log j (9-W) (-1) := by
  have hw := fibre_unit s hf hj hm
  have h₆₄ : Log j 64 0 := by
    have h : Reg j 64 0 := by simpa using reg_nat j 64 le_rfl
    exact (h.log s.c64).down (by norm_num)
  apply Log.improve
  intro u hu he
  let t := min (-1) (d+u)
  have ht : t≤ -1 := min_le_left _ _
  have ht₀ : t≤0 := by linarith
  have ht₁ : t≤d+u := min_le_right _ _
  have hr : Reg j 9 t := by simpa using reg_nat j 9 ht₀
  have hr' := hr.sub (he.reg hy hd.le ht₁) ht₀
  rw [sub_sub_cancel] at hr'
  have h₁ := (hr'.log hw).down (show t≤t-0 by simp)
  have h₂ := ((hr'.sub (reg_one j ht₀) ht₀).log hx).down (show t≤t-0 by simp)
  have h₃ := ((h₆₄.down ht₀).mul (hl.down ht) s.c64.ne hj.ne ht₀).mul
    (h₁.repeat_pow hw.ne ht₀ 3) (mul_ne_zero s.c64.ne hj.ne) (pow_ne_zero _ hw.ne) ht₀
  rw [← show (W-1)*(9-W)^3=64*J*W^3 from hf] at h₃
  have h₄ := h₃.cancel h₂ hx.ne (pow_ne_zero _ hy.ne) ht₀
  have h₅ := h₄.root hy.ne (show Eqv v ((3:ℕ):K) 0 by simpa using s.three) ht₀
  exact ⟨t,lt_min hu (by linarith),by simpa using h₅⟩

theorem nine_regular (s : Scale v 0 0) (hf : Poles.fibre (x^6) J)
    (hj : Eqv v J m) (hm : 3≤m) (hl : Log j J (-1))
    (hx : Eqv v (x^6-1) 0) : Reg j x 0 := by
  have hp : 0≤m := by linarith
  have hw := fibre_unit s hf hj hp
  have hy := ((good_orders s hf hj hp).resolve_left
    (fun h => by have := hx.unique h.1;linarith)).2
  have h := nine_log s hf hj hp hl hx hy (by linarith)
  have h₉ : Reg j 9 0 := by simpa using reg_nat j 9 le_rfl
  have h' := h₉.sub (h.reg hy (by linarith) (by linarith)) le_rfl
  rw [sub_sub_cancel] at h'
  exact ⟨(hw.unit_root (by decide)).ge,
    h'.2.pull_unit hw (s.six.shift (by norm_num)) (by decide) le_rfl⟩

variable [CharZero K]

theorem unit_regular (s : Scale v 0 b) (hw : Eqv v (x^6) 0)
    (hy : Eqv v (9-x^6) 0) (he : Reg j (eta (x^3)) 0) :
    Reg j x (-b) := by
  have hu := hw.unit_root (by decide)
  have ht := (hu.pow 3).shift (show ((3:ℕ):ℝ)*0=0 by simp)
  rw [show x^6=(x^3)^2 by ring] at hy
  have h := (eta_implicit ht hy he).root hu.ne
    (show Eqv v ((3:ℕ):K) b by simpa using s.three) le_rfl
  exact h.reg hu le_rfl (by linarith)

end FC.Jet
#print axioms FC.Jet.nine_regular
#print axioms FC.Jet.unit_regular
