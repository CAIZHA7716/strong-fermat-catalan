import OddJet

/-! The fourth-power numerator detects all three possible valuations
of T at 3. In the middle branch the square coordinate has positive
order. No Newton polygon or valuation of a chosen uniformizer is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Jet
variable {K : Type} [Field K] {v : Val K}
    {T W J x : K} {h m : ℝ}

theorem Scale.c27 (s : Scale v 0 1) : Eqv v 27 3 := by
  simpa only [Nat.cast_ofNat,mul_one,show (3:K)^3=27 by norm_num] using s.three.pow 3
theorem Scale.c18 (s : Scale v 0 1) : Eqv v 18 2 := by
  simpa only [zero_add,mul_one,show (2:K)*9=18 by norm_num] using s.two.mul s.nine

theorem three_unit_gap (s : Scale v 0 1) (hf : Poles.fibre W J)
    (hj : Eqv v J m) (hw : Eqv v W 0) :
    Eqv v (W-1) m ∧ Eqv v (9-W) 0 := by
  have hy := hw.sub_right s.nine.ge (by norm_num)
  obtain ⟨r,t,hr,ht,he,_⟩ := centre_data s hf hj hw
  exact ⟨hr.shift (by have := ht.unique hy;linarith),hy⟩

theorem one_sub_six (hu : Eqv v (x^6) 0) (hx : Eqv v (x^6-1) 0) :
    Eqv v (1-x) 0 := by
  have h := (hu.root (by decide)).shift (show 0/((6:ℕ):ℝ)=0 by norm_num)
  have h₁ := (val_one v).ge.sub h.ge
  by_contra hh
  obtain ⟨d,hd,he⟩ := Eqv.of_ge h₁ hh
  have hpow (n : ℕ) : Ge v (x^n) 0 := (h.ge.pow _).down (by simp)
  have hk := he.mul (((((hpow 5).add (hpow 4)).add (hpow 3)).add
    (hpow 2)).add h.ge |>.add (val_one v).ge)
  rw [show (1-x)*(x^5+x^4+x^3+x^2+x+1)= -(x^6-1) by ring] at hk
  have := hk.bound hx.neg
  linarith

variable [CharZero K]

theorem fibre_nonzero (hf : Poles.fibre W J) : W≠0 := by
  rintro rfl
  norm_num [Poles.fibre] at hf

theorem three_orders (s : Scale v 0 1) (ht : T≠0) (he : Eqv v (eta T) h)
    (hh : h=0 ∨ 1≤h) :
    Eqv v T 0 ∨ Eqv v T 1 ∨ (Eqv v T (3/4) ∧ 1≤h) := by
  obtain ⟨d,hd⟩ := finite v ht
  have h₄ := hd.pow 4
  have h₂ := s.c18.mul (hd.pow 2)
  have hv := (s.eight.mul he).mul (hd.pow 3)
  rw [← eta_identity ht] at hv
  simp only [Nat.cast_ofNat,mul_zero,zero_add] at h₄ h₂ hv
  rcases lt_trichotomy d (3/4) with hl|hl|hl
  · have H := ((h₄.add_ge h₂.ge (by linarith)).sub s.c27 (by linarith)).unique hv
    exact Or.inl (hd.shift (by rcases hh with h|h <;> linarith))
  · have hg : Ge v (T^4+18*T^2-27) 3 :=
      ((h₄.ge.down (by linarith : (3:ℝ)≤4*d)).add (h₂.ge.down (by linarith))).sub s.c27.ge
    have H := hg.bound hv
    exact Or.inr (Or.inr ⟨hd.shift hl,by rcases hh with h|h <;> linarith⟩)
  have hg := (h₄.ge.down (show min (4*d) (2+2*d)≤4*d from min_le_left _ _)).add
    (h₂.ge.down (min_le_right _ _))
  have H := (s.c27.sub_right hg (lt_min (by linarith) (by linarith))).unique hv
  exact Or.inr (Or.inl (hd.shift (by rcases hh with h|h <;> linarith)))

end FC.Jet
#print axioms FC.Jet.one_sub_six
#print axioms FC.Jet.three_orders
