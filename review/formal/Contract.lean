import Jet

/-! A common argument for the two pole branches. If the current bound
for a logarithmic coefficient were below the target, the equation would
force a strictly better bound. This works even if a coefficient vanishes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Jet

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x y k r : K} {a b e : ℝ}

theorem val_one (v : Val K) : Eqv v 1 0 := v.map_one

theorem Ge.one_sub (h : Ge v x a) (ha : 0<a) : Eqv v (1-x) 0 := by
  have hv : v 1<v x := (show v 1=↑(0:ℝ) from v.map_one).trans_lt
    ((WithTop.coe_lt_coe.mpr ha).trans_le h)
  exact Eq.trans (v.map_sub_eq_of_lt_left hv) v.map_one

theorem Log.repeat_pow (h : Log j x a) (hx : x≠0) (ha : a≤0) (n : ℕ) :
    Log j (x^n) a := by
  induction n with
  | zero => rw [pow_zero];exact (log_one j).down ha
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul h (pow_ne_zero n hx) hx ha

theorem diff_one (j : Lift v E) : Diff j 1 0 := by
  simpa only [zero_add] using (log_one j).diff (val_one v).ge

theorem Log.one_sub (h : Log j x a) (hv : Ge v x b) (hb : 0<b)
    {t : ℝ} (ht : t≤0) (he : t≤b+a) : Log j (1-x) t := by
  have h₁ : Diff j (1-x) t := ((diff_one j).down ht).sub ((h.diff hv).down he)
    (val_one v).ge (hv.down hb.le) ht
  simpa only [sub_zero] using h₁.log (hv.one_sub hb)

theorem Log.improve (x : K) (t : ℝ)
    (h : ∀ d<t, Log j x d → ∃ y, d<y ∧ Log j x y) : Log j x t :=
  Ge.force (j.L x) t h

/-- This lemma requires only that the constants have rational log bound
and that both perturbations have value at least e+1. -/
theorem contraction {n : ℕ} (hx : x≠0) (hk : k≠0) (hr : r≠0)
    (hN : Eqv v (n:K) e) (he : 0≤e) (hK : Log j k (-1)) (hR : Log j r (-1))
    (hu : Ge v (x^6) (e+1)) (hw : Ge v (x^6*r) (e+1))
    (eq : x^n=k*(1-x^6)*(1-x^6*r)^3) : Log j x (-1-e) := by
  apply Log.improve
  intro d hd hh
  let t := min (-1) (e+1+d)
  have ht : t≤-1 := min_le_left _ _
  have ht0 : t≤0 := by linarith only [ht]
  have ht' : t≤e+1+d := min_le_right _ _
  have ha : 0<e+1 := by linarith
  have hv := hh.repeat_pow hx (by linarith) 6
  have hv' := hv.mul (hR.down (by linarith only [he,hd])) (pow_ne_zero 6 hx) hr (by linarith)
  have h₁ := hv.one_sub hu ha ht0 ht'
  have h₂ := hv'.one_sub hw ha ht0 ht'
  have hne := (hu.one_sub ha).ne
  have hne' := (hw.one_sub ha).ne
  have hn : Log j (x^n) t := by
    rw [eq]
    exact ((hK.down ht).mul h₁ hk hne ht0).mul (h₂.repeat_pow hne' ht0 3)
      (mul_ne_zero hk hne) (pow_ne_zero 3 hne') ht0
  refine ⟨t-e,?_,hn.root hx hN ht0⟩
  apply lt_sub_iff_add_lt.mpr
  exact lt_min (by linarith) (by linarith)

section
variable [CharZero K] {J : K}

theorem small_equation (hj : J≠0) (h : Poles.fibre (x^6) J) :
    x^18= (-(9:K)^3/(64*J))*(1-x^6)*(1-x^6*(1/9))^3 := by
  unfold Poles.fibre at h
  field_simp
  linear_combination -h

theorem large_equation (hx : x≠0) (hj : J≠0) (h : Poles.fibre (x^6) J) :
    (x⁻¹)^6= (-(1:K)/(64*J))*(1-(x⁻¹)^6)*(1-(x⁻¹)^6*9)^3 := by
  unfold Poles.fibre at h
  field_simp
  linear_combination -h

def RationalLaw (j : Lift v E) := ∀ a : ℚ, a≠0 → Log j (a:K) (-1)

theorem rational_small (hr : RationalLaw j) {u : ℚ} (hu : u≠0) :
    Log j (-(9:K)^3/(64*(u:K))) (-1) ∧ Log j ((1:K)/9) (-1) := by
  constructor
  · have hh := hr (-(9:ℚ)^3/(64*u)) (by exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hu))
    rw [Rat.cast_div,Rat.cast_neg,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_ofNat] at hh
    exact hh
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hr (1/9) (by norm_num)

theorem rational_large (hr : RationalLaw j) {u : ℚ} (hu : u≠0) :
    Log j (-(1:K)/(64*(u:K))) (-1) ∧ Log j (9:K) (-1) := by
  constructor
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_mul] using
      hr (-(1:ℚ)/(64*u)) (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hu))
  · simpa only [Rat.cast_ofNat] using hr 9 (by norm_num)
end

end FC.Jet
#print axioms FC.Jet.contraction
#print axioms FC.Jet.small_equation
#print axioms FC.Jet.large_equation
