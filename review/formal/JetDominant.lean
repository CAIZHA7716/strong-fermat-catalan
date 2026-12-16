import JetPoly

/-! Isolate one monomial with exponent prime to the residue
characteristic. The other terms need a strictly better estimate
only under the hypothesis that the desired bound fails. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}

theorem dominant {x k : K} {n : ℕ} {θ t u stride : ℝ}
    (hx : x≠0) (hn : Eqv v (n:K) 0) (ht : t≤0) (hk : Log j k u) (hk' : t≤u)
    (hθ : Eqv v (k*x^n) θ) (hstride : θ<stride)
    (gain : ∀ d<t, Log j x d → Reg j (k*x^n) (min (θ+t) (stride+d))) :
    Log j x t := by
  apply Log.improve
  intro d hd hl
  let a := min (θ+t) (stride+d)
  have ha : a-θ≤t := by have : a≤θ+t := min_le_left _ _;linarith
  have he : Log j (k*x^n) (a-θ) := (gain d hd hl).log hθ
  have h₁ := he.cancel (hk.down (ha.trans hk')) (left_ne_zero_of_mul hθ.ne)
    (pow_ne_zero n hx) (ha.trans ht)
  have h₂ := h₁.root hx hn (ha.trans ht)
  rw [sub_zero] at h₂
  exact ⟨a-θ,lt_sub_iff_add_lt.mpr (lt_min (by linarith) (by linarith)),h₂⟩

/-- Allow the coefficient bound at a rational multiple of the fourth
power to use the factor 4 in the logarithmic derivative. -/
theorem fourth_at_two {x : K} {a d t : ℝ} (s : Scale v 1 0) (hx : Eqv v x a)
    (h : Log j x d) (ht : t≤0) (ht' : t≤2+d) : Log j (x^4) t := by
  have h4 : Ge v ((4:ℕ):K) 2 := by
    rw [Nat.cast_ofNat];exact s.four.ge.down (by norm_num)
  exact h.pow_at hx.ne h4 ht ht'

end FC.Jet
#print axioms FC.Jet.dominant
