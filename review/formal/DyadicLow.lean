import JetDominant
import JetEta

/-! Two shallow dyadic cases, one dominant-monomial argument.
For v₂(B)=0 it is 5q, for v₂(B)=3 it is 6h³. Neither argument
differentiates a polynomial with nonintegral coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] [CharZero K]
    {v : Val K} {j : Lift v E} {T J : K}

theorem zero_log (s : Scale v 1 0) (r : RationalLaw j) (ht : Eqv v T 0)
    (hx : Eqv v (T-1) (3/4)) (he : Ge v (eta T) 1) (hD : Diff j (eta T) 0) :
    Log j (T-1) (-(7/4)) := by
  let x := T-1
  have h5 : Log j (5:K) (-1) := by simpa only [Rat.cast_ofNat] using r 5 (by norm_num)
  have h₅ : Eqv v (5*x^1) (3/4) := by rw [pow_one];exact (s.five.mul hx).shift (by norm_num)
  refine dominant (stride:=5/4) hx.ne (by simpa using val_one v) (by norm_num) h5
    (by norm_num) h₅ (by norm_num) ?_
  intro d hd h
  let t := min (3/4+ -(7/4)) (5/4+d)
  have ht₁ : t≤-1 := (min_le_left _ _).trans (by norm_num)
  have ht₀ : t≤0 := by linarith
  have ht₂ : t≤5/4+d := min_le_right _ _
  have H₂ : Log j 2 (-1) := by simpa only [Rat.cast_ofNat] using r 2 (by norm_num)
  have H₃ : Log j 3 (-1) := by simpa only [Rat.cast_ofNat] using r 3 (by norm_num)
  have H₈ : Log j 8 (-1) := by simpa only [Rat.cast_ofNat] using r 8 (by norm_num)
  have h₂ : Reg j (3*x^2) t :=
    h.polyPower hx H₃ s.three 2 (by linarith) (by linarith) (by norm_num) (by norm_num;linarith)
  have h₃ : Reg j (x^3/2) t := by
    rw [div_eq_mul_inv,mul_comm]
    exact h.polyPower hx (H₂.inv s.two.ne (by norm_num)) s.two.inv 3
      (by linarith) (by linarith) (by norm_num) (by norm_num;linarith)
  have h₄ : Reg j (x^4/8) t := by
    have hh := fourth_at_two s hx h ht₀ (by linarith)
    have hh' := hh.div (H₈.down ht₁) (pow_ne_zero 4 hx.ne) s.eight.ne ht₀
    exact hh'.reg ((hx.pow 4).div s.eight) (by norm_num) (by norm_num)
  have hd₁ : 3/4+d≤0 := by linarith
  have hT : Reg j T (3/4+d) := by
    have hh := (h.reg hx (by norm_num) le_rfl).add (reg_one j hd₁) hd₁
    rwa [sub_add_cancel] at hh
  have h₀ : Reg j (eta T*T^3) t := by
    have ht' := hT.pow hd₁ 3
    refine ⟨((he.mul ht'.1).down (by norm_num)),?_⟩
    exact hD.prod ht'.2 he ht'.1 (by norm_num) le_rfl ht₀ (by linarith) (by linarith)
  rw [pow_one,eta_expand ht.ne]
  exact ((((h₀.add (reg_one j ht₀) ht₀).sub h₂ ht₀).sub h₃ ht₀).sub h₄ ht₀)

theorem three_log (s : Scale v 1 0) (r : RationalLaw j) (ht : Eqv v T 0)
    (hh : Eqv v (shift2 T) (1/4)) (he : Eqv v (halfEta T) 1)
    (hD : Diff j (halfEta T) 0) : Log j (shift2 T) (-(7/4)) := by
  let x := shift2 T
  have h6 : Log j (6:K) (-1) := by simpa only [Rat.cast_ofNat] using r 6 (by norm_num)
  have hv : Eqv v 6 1 := by simpa only [Nat.cast_ofNat,add_zero] using s.six
  have h₆ : Eqv v (6*x^3) (7/4) := (hv.mul (hh.pow 3)).shift (by norm_num)
  refine dominant (stride:=2) hh.ne (by simpa using s.three) (by norm_num) h6
    (by norm_num) h₆ (by norm_num) ?_
  intro d hd h
  let t := min (7/4+ -(7/4)) (2+d)
  have ht₀ : t≤0 := (min_le_left _ _).trans (by norm_num)
  have ht₂ : t≤2+d := min_le_right _ _
  have H₂ : Log j 2 (-1) := by simpa only [Rat.cast_ofNat] using r 2 (by norm_num)
  have H₈ : Log j 8 (-1) := by simpa only [Rat.cast_ofNat] using r 8 (by norm_num)
  have H₁₂ : Log j 12 (-1) := by simpa only [Rat.cast_ofNat] using r 12 (by norm_num)
  have h₂ : Reg j (12*x^2) t :=
    h.polyPower hh H₁₂ s.twelve 2 (by linarith) (by linarith) (by norm_num) (by norm_num;linarith)
  have h₁ : Reg j (8*x) t :=
    h.polyTerm hh H₈ s.eight (by linarith) (by linarith) (by norm_num) (by linarith)
  have h₄ : Reg j (x^4) t :=
    (fourth_at_two s hh h ht₀ ht₂).reg (hh.pow 4) (by norm_num) (by norm_num)
  have hd₁ : 5/4+d≤0 := by linarith
  have hT : Reg j T (5/4+d) := by
    have h₃ := h.polyTerm hh H₂ s.two (by linarith) (by linarith) (by norm_num)
      (show 5/4+d≤1+1/4+d by linarith)
    have hi := (reg_one j hd₁).add h₃ hd₁
    rwa [recover_T] at hi
  have h₀ : Reg j (halfEta T*T^3) t := by
    have ht' := hT.pow hd₁ 3
    refine ⟨(he.ge.mul ht'.1).down (by norm_num),?_⟩
    exact hD.prod ht'.2 he.ge ht'.1 (by norm_num) le_rfl ht₀ (by linarith) (by linarith)
  rw [shifted_expand ht.ne]
  exact ((h₀.sub h₄ ht₀).sub h₂ ht₀).sub h₁ ht₀

end FC.Jet
#print axioms FC.Jet.zero_log
#print axioms FC.Jet.three_log
