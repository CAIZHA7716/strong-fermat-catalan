import JetDepth
import Contract

/-! Estimates for integral expressions built from possibly nonintegral
coefficients. The two coordinates are kept together to avoid applying
the difference rule to a nonintegral intermediate expression. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x y : K} {a b c d t : ℝ}

theorem Log.pow_at (h : Log j x a) (hx : x≠0) {n : ℕ} (hn : Ge v (n:K) b)
    (ht : t≤0) (h₁ : t≤b+a) : Log j (x^n) t := by
  have h' := hn.map j
  rw [map_natCast] at h'
  exact ((h'.mul h).down h₁).transfer (power_error j hx n) ht

def Reg (j : Lift v E) (x : K) (a : ℝ) := Ge v x 0 ∧ Diff j x a

theorem Log.reg (h : Log j x a) (hx : Eqv v x b) (hb : 0≤b)
    (ht : t≤b+a) : Reg j x t := ⟨hx.ge.down hb,(h.diff hx.ge).down ht⟩

theorem Log.reg_ge (h : Log j x a) (hx : Ge v x b) (hb : 0≤b)
    (ht : t≤b+a) : Reg j x t := ⟨hx.down hb,(h.diff hx).down ht⟩

theorem Reg.down (h : Reg j x a) (ht : t≤a) : Reg j x t := ⟨h.1,h.2.down ht⟩
theorem Reg.add (h : Reg j x t) (h' : Reg j y t) (ht : t≤0) : Reg j (x+y) t :=
  ⟨h.1.add h'.1,h.2.add h'.2 h.1 h'.1 ht⟩
theorem Reg.sub (h : Reg j x t) (h' : Reg j y t) (ht : t≤0) : Reg j (x-y) t :=
  ⟨h.1.sub h'.1,h.2.sub h'.2 h.1 h'.1 ht⟩
theorem Reg.mul (h : Reg j x t) (h' : Reg j y t) (ht : t≤0) : Reg j (x*y) t :=
  ⟨(h.1.mul h'.1).down (by simp),h.2.mul h'.2 h.1 h'.1 ht⟩
theorem Reg.pow (h : Reg j x t) (ht : t≤0) (n : ℕ) : Reg j (x^n) t :=
  ⟨(h.1.pow n).down (by simp),h.2.pow h.1 ht n⟩
theorem Reg.neg (h : Reg j x t) (ht : t≤0) : Reg j (-x) t :=
  ⟨h.1.neg,h.2.neg h.1 ht⟩
theorem Reg.log (h : Reg j x t) (hx : Eqv v x a) : Log j x (t-a) := h.2.log hx

theorem reg_one (j : Lift v E) (ht : t≤0) : Reg j 1 t :=
  ⟨(val_one v).ge,(diff_one j).down ht⟩

theorem reg_nat (j : Lift v E) (n : ℕ) (ht : t≤0) : Reg j (n:K) t :=
  ⟨(diff_nat j n).2,(diff_nat j n).1.down ht⟩

theorem Scale.four (s : Scale v a b) : Eqv v 4 (2*a) := by
  simpa only [Nat.cast_ofNat,show (2:K)^2=4 by norm_num] using s.two.pow 2
theorem Scale.eight (s : Scale v a b) : Eqv v 8 (3*a) := by
  simpa only [Nat.cast_ofNat,show (2:K)^3=8 by norm_num] using s.two.pow 3
theorem Scale.twelve (s : Scale v a b) : Eqv v 12 (2*a+b) := by
  simpa only [show (4:K)*3=12 by norm_num] using s.four.mul s.three
theorem Scale.five (s : Scale v 1 b) : Eqv v 5 0 := by
  simpa only [show (1:K)+4=5 by norm_num] using (val_one v).add_ge s.four.ge (by norm_num)

theorem Log.polyTerm (h : Log j x a) (hx : Eqv v x b) (hl : Log j y c)
    (hy : Eqv v y d) (ha : a≤0) (hac : a≤c) (h0 : 0≤d+b) (ht : t≤d+b+a) :
    Reg j (y*x) t := ((hl.down hac).mul h hy.ne hx.ne ha).reg (hy.mul hx) h0 ht

theorem Log.polyPower (h : Log j x a) (hx : Eqv v x b) (hl : Log j y c)
    (hy : Eqv v y d) (n : ℕ) (ha : a≤0) (hac : a≤c) (h0 : 0≤d+n*b)
    (ht : t≤d+n*b+a) : Reg j (y*x^n) t :=
  (h.repeat_pow hx.ne ha n).polyTerm (hx.pow n) hl hy ha hac h0 ht

theorem Log.product_reg (h : Log j x a) (hx : Eqv v x b) (hl : Log j y c)
    (hy : Eqv v y d) (ha : a≤0) (hac : a≤c) (h0 : 0≤d+b) (ht : t≤d+b+a) :
    Reg j (x*y) t := by rw [mul_comm];exact h.polyTerm hx hl hy ha hac h0 ht

/-- If y has positive valuation and y(1-y) has integral differential,
then y has integral differential. No separability oracle is needed. -/
theorem recover_small (hx : Eqv v x b) (hb : 0<b) (hl : Diff j (x*(1-x)) 0) :
    Diff j x 0 := by
  apply Ge.force
  intro d hd hh
  have h : Diff j x d := hh
  let t := min 0 (b+d)
  have ht : t≤0 := min_le_left _ _
  have ht' : t≤b+d := min_le_right _ _
  have h₂ := h.prod h hx.ge hx.ge hb.le hb.le ht (by linarith) ht'
  have he := (hl.down ht).add h₂ ((hx.ge.mul (hx.ge.one_sub hb).ge).down (by linarith))
    ((hx.ge.mul hx.ge).down (by linarith)) ht
  rw [show x*(1-x)+x*x=x by ring] at he
  exact ⟨t,lt_min hd (by linarith),he⟩

end FC.Jet
#print axioms FC.Jet.recover_small
#print axioms FC.Jet.Log.polyPower
