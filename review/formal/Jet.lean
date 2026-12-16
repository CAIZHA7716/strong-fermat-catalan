import Poles

/-! The first coefficient takes values in a possibly larger field.
This file uses only valuation axioms and two explicit consequences of
the first-order comparison in B, Lemma 4.1: compatible products up to
integral log error, and the polynomial rule for integral differences.
It does not construct the Fontaine ring or its evaluation maps. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Jet

abbrev Val (K : Type) [Field K] := AddValuation K (WithTop ℝ)
variable {K E : Type} [Field K] [Field E]

def Ge (v : Val K) (x : K) (a : ℝ) : Prop := (a:WithTop ℝ) ≤ v x
def Eqv (v : Val K) (x : K) (a : ℝ) : Prop := v x=↑a

variable {v : Val K} {x y z : K} {a b c t : ℝ}

theorem Eqv.ge (h : Eqv v x a) : Ge v x a := Eq.ge h

theorem Eqv.ne (h : Eqv v x a) : x≠0 := by
  intro hx
  unfold Eqv at h
  rw [hx,v.map_zero] at h
  exact WithTop.coe_ne_top h.symm

theorem Eqv.unique (ha : Eqv v x a) (hb : Eqv v x b) : a=b :=
  WithTop.coe_eq_coe.mp (Eq.trans (Eq.symm ha) hb)

theorem finite (v : Val K) (hx : x≠0) : ∃ r, Eqv v x r := by
  have hne : v x ≠ ⊤ := by
    intro hu
    have h := congrArg v (mul_inv_cancel₀ hx)
    rw [v.map_mul,hu,top_add,v.map_one] at h
    exact WithTop.coe_ne_top (show (↑(0:ℝ):WithTop ℝ)=⊤ from h.symm)
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hne
  exact ⟨r,hr.symm⟩

theorem Eqv.mul (h : Eqv v x a) (k : Eqv v y b) : Eqv v (x*y) (a+b) := by
  unfold Eqv at *
  rw [v.map_mul,h,k,WithTop.coe_add]

theorem Eqv.pow (h : Eqv v x a) (n : ℕ) : Eqv v (x^n) (n*a) := by
  unfold Eqv at *
  rw [v.map_pow,h,←WithTop.coe_nsmul,nsmul_eq_mul]

theorem Eqv.inv (h : Eqv v x a) : Eqv v x⁻¹ (-a) := by
  unfold Eqv at *
  rw [v.map_inv,h];rfl

theorem Eqv.div (h : Eqv v x a) (k : Eqv v y b) : Eqv v (x/y) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg];exact h.mul k.inv

theorem Eqv.sub (h : Eqv v x a) (k : Eqv v y b) (hab : a<b) : Eqv v (x-y) a := by
  have hl : v x<v y := by rw [show v x=↑a from h,show v y=↑b from k];exact WithTop.coe_lt_coe.mpr hab
  exact Eq.trans (v.map_sub_eq_of_lt_left hl) h

theorem Ge.down (h : Ge v x a) (hl : b≤a) : Ge v x b :=
  (WithTop.coe_le_coe.mpr hl).trans h

theorem Ge.add (h : Ge v x a) (k : Ge v y a) : Ge v (x+y) a := v.map_le_add h k
theorem Ge.sub (h : Ge v x a) (k : Ge v y a) : Ge v (x-y) a := v.map_le_sub h k

theorem Ge.mul (h : Ge v x a) (k : Ge v y b) : Ge v (x*y) (a+b) := by
  unfold Ge
  rw [v.map_mul,WithTop.coe_add]
  exact add_le_add h k

theorem Ge.cancel (h : Ge v (x*y) c) (k : Eqv v x a) : Ge v y (c-a) := by
  have hh := k.inv.ge.mul h
  rw [inv_mul_cancel_left₀ k.ne,show -a+c=c-a by ring] at hh
  exact hh

theorem Ge.swap (h : Ge v (x-y) a) : Ge v (y-x) a := by
  unfold Ge
  rw [v.map_sub_swap]
  exact h

theorem Ge.transfer (h : Ge v x a) (k : Ge v (y-x) 0) (ha : a≤0) : Ge v y a := by
  simpa only [sub_add_cancel] using (k.down ha).add h

theorem Ge.force (x : K) (a : ℝ) (h : ∀ b<a, Ge v x b → ∃ c, b<c ∧ Ge v x c) :
    Ge v x a := by
  by_contra hh
  have lt : v x<↑a := lt_of_not_ge hh
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt.trans_le le_top))
  have hb' : v x=↑b := hb.symm
  obtain ⟨c,hc,hc'⟩ := h b (WithTop.coe_lt_coe.mp (hb' ▸ lt)) hb'.ge
  exact (not_lt_of_ge (show (c:WithTop ℝ)≤v x from hc')) (by rw [hb'];exact WithTop.coe_lt_coe.mpr hc)

structure Lift (v : Val K) (E : Type) [Field E] where
  w : Val E
  φ : K →+* E
  compatible : ∀ x, w (φ x)=v x
  L : K → E
  logMul : ∀ x y : K, x≠0 → y≠0 → Ge w (L (x*y) - (L x+L y)) 0
  diffSub : ∀ x y : K, Ge v x 0 → Ge v y 0 →
    Ge w (φ (x-y)*L (x-y)-(φ x*L x-φ y*L y)) 0

def Log (j : Lift v E) (x : K) (a : ℝ) := Ge j.w (j.L x) a
def Diff (j : Lift v E) (x : K) (a : ℝ) := Ge j.w (j.φ x*j.L x) a

variable {j : Lift v E}

theorem Log.down (h : Log j x a) (hl : b≤a) : Log j x b := Ge.down h hl
theorem Diff.down (h : Diff j x a) (hl : b≤a) : Diff j x b := Ge.down h hl

theorem Ge.map (h : Ge v x a) (j : Lift v E) : Ge j.w (j.φ x) a := by
  unfold Ge;rw [j.compatible];exact h
theorem Eqv.map (h : Eqv v x a) (j : Lift v E) : Eqv j.w (j.φ x) a := by
  unfold Eqv;rw [j.compatible];exact h

theorem Log.diff (h : Log j x a) (k : Ge v x b) : Diff j x (b+a) := (k.map j).mul h
theorem Diff.log (h : Diff j x a) (k : Eqv v x b) : Log j x (a-b) :=
  Ge.cancel h (k.map j)

theorem Diff.sub (h : Diff j x a) (k : Diff j y a) (hx : Ge v x 0) (hy : Ge v y 0)
    (ha : a≤0) : Diff j (x-y) a :=
  (Ge.sub h k).transfer (j.diffSub x y hx hy) ha

theorem Log.mul (h : Log j x a) (k : Log j y a) (hx : x≠0) (hy : y≠0)
    (ha : a≤0) : Log j (x*y) a :=
  (Ge.add h k).transfer (j.logMul x y hx hy) ha

theorem Log.cancel (h : Log j (x*y) a) (k : Log j x a) (hx : x≠0) (hy : y≠0)
    (ha : a≤0) : Log j y a := by
  have hp := Ge.transfer h (j.logMul x y hx hy).swap ha
  simpa only [Log,add_sub_cancel_left] using hp.sub k

theorem log_one (j : Lift v E) : Log j 1 0 := by
  have h := j.logMul 1 1 one_ne_zero one_ne_zero
  rw [one_mul,show j.L 1-(j.L 1+j.L 1)= -(j.L 1) by ring] at h
  unfold Log Ge
  rw [← j.w.map_neg]
  exact h

theorem Log.inv (h : Log j x a) (hx : x≠0) (ha : a≤0) : Log j x⁻¹ a := by
  have h1 : Log j (x*x⁻¹) a := by rw [mul_inv_cancel₀ hx];exact (log_one j).down ha
  exact h1.cancel h hx (inv_ne_zero hx) ha

theorem Log.div (h : Log j x a) (k : Log j y a) (hx : x≠0) (hy : y≠0)
    (ha : a≤0) : Log j (x/y) a := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv hy ha) hx (inv_ne_zero hy) ha

theorem power_error (j : Lift v E) (hx : x≠0) (n : ℕ) :
    Ge j.w (j.L (x^n) - n*j.L x) 0 := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,sub_zero]
    exact log_one j
  | succ n ih =>
    have h := (j.logMul _ _ (pow_ne_zero n hx) hx).add ih
    rw [pow_succ,Nat.cast_succ]
    convert h using 1
    ring

theorem Log.pow (h : Log j x a) (hx : x≠0) {n : ℕ} (hn : Eqv v (n:K) b) (hab : b+a≤0) :
    Log j (x^n) (b+a) := by
  have h₁ := hn.map j
  rw [map_natCast] at h₁
  exact (h₁.ge.mul h).transfer (power_error j hx n) hab

theorem Log.root {n : ℕ} (h : Log j (x^n) a) (hx : x≠0) (hn : Eqv v (n:K) b) (ha : a≤0) :
    Log j x (a-b) := by
  have h₁ := hn.map j
  rw [map_natCast] at h₁
  exact (Ge.transfer h (power_error j hx n).swap ha).cancel h₁

end FC.Jet
#print axioms FC.Jet.Log.root
#print axioms FC.Jet.Ge.force
