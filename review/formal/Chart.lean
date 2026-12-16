import JetArithmetic

/-! Change of homogeneous coordinates in the Eisenstein model.
At 3 a common positive factor of the derivative of the fractional
linear transformation must be retained. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x z w : K} {a b t u : ℝ}

structure Eisen (z w : K) : Prop where
  left : z^3=1
  right : w^3=1
  sum : z+w= -1
  det : (z-w)^2= -3

theorem eisen {z : K} (h : z^2+z+1=0) : Eisen z (z^2) where
  left := by linear_combination (z-1)*h
  right := by rw [←pow_mul,mul_comm,pow_mul,show z^3=1 by linear_combination (z-1)*h];norm_num
  sum := by linear_combination h
  det := by linear_combination (z^2-3*z+3)*h

theorem Eisen.flip (s : Eisen z w) : Eisen w z :=
  ⟨s.right,s.left,add_comm _ _ |>.trans s.sum,(sub_sq_comm _ _).trans s.det⟩

theorem cube_unit (v : Val K) (h : z^3=1) : Eqv v z 0 := by
  have hz : Eqv v (z^3) 0 := by rw [h];exact val_one v
  simpa only [zero_div] using hz.root (by decide)

theorem Eisen.rho (e : Eisen z w) (s : Scale v a b) : Eqv v (z-w) (b/2) := by
  have h : Eqv v ((z-w)^2) b := by rw [e.det];exact s.three.neg
  simpa only [Nat.cast_ofNat] using h.root (by decide)

theorem cube_log (j : Lift v E) (s : Scale v a 0) (h : z^3=1) : Log j z 0 := by
  have hn : Eqv v ((3:ℕ):K) 0 := by simpa using s.three
  have h₁ : Log j (z^3) 0 := by rw [h];exact log_one j
  simpa only [sub_zero] using h₁.root (cube_unit v h).ne hn le_rfl

theorem cube_diff (j : Lift v E) (s : Scale v a 0) (h : z^3=1) : Diff j z 0 := by
  simpa only [zero_add] using (cube_log j s h).diff (cube_unit v h).ge

def Row (z w x s : K) :=
  s*(1-x)=z-w*x ∨ s*(z-w*x)=1-x

theorem Row.reverse {s : K} (hx : x≠0) (h : Row w z x⁻¹ s) : Row z w x s := by
  rcases h with h|h
  · left;field_simp at h;linear_combination -h
  · right;field_simp at h;linear_combination -h

theorem chart_unit (s : Scale v a 0) (e : Eisen z w) (hx : Ge v x 0)
    (h : Diff j x t) (ht : t≤0) :
    ∃ y, Row z w x y ∧ Ge v y 0 ∧ Diff j y t := by
  have hw := cube_unit v e.right
  have hz := cube_unit v e.left
  have he := e.rho s
  rw [zero_div] at he
  have hd := (val_one v).ge.sub hx
  have hh := hw.ge.mul hx
  rw [add_zero] at hh
  have hv := hz.ge.sub hh
  have hd' := ((diff_one j).down ht).sub h (val_one v).ge hx ht
  have hv' := ((cube_diff j s e.left).down ht).sub
    (((cube_diff j s e.right).down ht).mul h hw.ge hx ht) hz.ge hh ht
  by_cases hu : Eqv v (1-x) 0
  · refine ⟨(z-w*x)/(1-x),Or.inl (div_mul_cancel₀ _ hu.ne),?_,hv'.unitDiv hd' hv hu ht⟩
    rw [div_eq_mul_inv];exact (hv.mul hu.inv.ge).down (by norm_num)
  obtain ⟨d,hp,hd₁⟩ := Eqv.of_ge hd hu
  have hv₁ := he.add_ge (hw.ge.mul hd₁) (by linarith)
  rw [show z-w+w*(1-x)=z-w*x by ring] at hv₁
  refine ⟨(1-x)/(z-w*x),Or.inr (div_mul_cancel₀ _ hv₁.ne),?_,hd'.unitDiv hv' hd hv₁ ht⟩
  rw [div_eq_mul_inv];exact (hd.mul hv₁.inv.ge).down (by norm_num)

theorem rho_diff (s : Scale v 0 1) (e : Eisen z w) (r : RationalLaw j) :
    Diff j (z-w) (-(1/2)) := by
  have hr : Log j ((z-w)^2) (-1) := by
    rw [e.det];simpa only [Rat.cast_neg,Rat.cast_ofNat] using r (-3) (by norm_num)
  have hn : Eqv v ((2:ℕ):K) 0 := by simpa using s.two
  have h := (hr.root (e.rho s).ne hn (by norm_num)).diff (e.rho s).ge
  exact h.down (by norm_num)

variable [CharZero K]

theorem cube_third (s : Scale v 0 1) (e : Eisen z w) (r : RationalLaw j) :
    Diff j w (-(1/2)) := by
  have h := ((diff_one j).neg (val_one v).ge le_rfl).down
    (by norm_num : -(1/2:ℝ) ≤ 0)
  have hv := (val_one v).neg.ge
  have he := (e.rho s).ge.down (by norm_num : (0:ℝ) ≤ 1/2)
  have h₁ := h.sub (rho_diff s e r) hv he (by norm_num)
  have hh := h₁.unitDiv ((diff_two j).down (by norm_num)) (hv.sub he) s.two (by norm_num)
  rw [show (-1-(z-w))/2=w by apply (div_eq_iff (by norm_num : (2:K)≠0)).mpr;linear_combination -e.sum] at hh
  exact hh

theorem chart_three (s : Scale v 0 1) (e : Eisen z w) (r : RationalLaw j)
    (hx : Ge v x 0) (hu : Eqv v (1-x) 0) (h : Diff j x t) (ht : t≤0)
    (hu₁ : u≤ -(1/2)) (hu₂ : u≤1/2+t) :
    ∃ y, Row z w x y ∧ Ge v y 0 ∧ Diff j y u := by
  have hn := ((diff_one j).down ht).sub h (val_one v).ge hx ht
  have hn' := hn.unitInv hu ht
  have h0 : u≤0 := by linarith
  have hv := e.rho s
  have hi : Ge v (1-x)⁻¹ 0 := hu.inv.ge.down (by norm_num)
  have hd := (rho_diff s e r).prod hn' hv.ge hi (by norm_num) le_rfl h0 (by linarith) hu₂
  have hv₁ := (hv.ge.mul hi).down (by norm_num : (0:ℝ)≤1/2+0)
  have hw := (cube_unit v e.right).ge
  refine ⟨w+(z-w)*(1-x)⁻¹,Or.inl ?_,hw.add hv₁,((cube_third s e r).down hu₁).add hd hw hv₁ h0⟩
  rw [add_mul,mul_assoc,inv_mul_cancel₀ hu.ne];ring

end FC.Jet
#print axioms FC.Jet.chart_unit
#print axioms FC.Jet.chart_three
