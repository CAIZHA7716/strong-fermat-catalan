import JetArithmetic

/-! Exact local depths before any logarithmic or height inequality.
The same two-point valuation calculation is used twice at 2. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Jet
variable {K : Type} [Field K] {v : Val K} {x y W J T : K} {a b c d m w : ℝ}

theorem Ge.bound (h : Ge v x a) (k : Eqv v x b) : a≤b :=
  WithTop.coe_le_coe.mp (le_trans h (Eq.le k))

theorem Eqv.shift (h : Eqv v x a) (he : a=b) : Eqv v x b := he ▸ h

theorem Eqv.two_point (h : Eqv v x a) (k : Eqv v y b) (p : Eqv v (x+y) c) :
    (a=b ∧ a≤c) ∨ (a=c ∧ a<b) ∨ (b=c ∧ b<a) := by
  rcases lt_trichotomy a b with ht|ht|ht
  · exact Or.inr (Or.inl ⟨(h.add_ge k.ge ht).unique p,ht⟩)
  · subst b;exact Or.inl ⟨rfl,(h.ge.add k.ge).bound p⟩
  rw [add_comm] at p
  exact Or.inr (Or.inr ⟨(k.add_ge h.ge ht).unique p,ht⟩)

theorem pair_data (h : Eqv v (x*y^3) m) (h₁ : Eqv v (x+y) c) :
    ∃ a b, Eqv v x a ∧ Eqv v y b ∧ a+3*b=m ∧
      ((a=b ∧ a≤c) ∨ (a=c ∧ a<b) ∨ (b=c ∧ b<a)) := by
  have hx : x≠0 := left_ne_zero_of_mul h.ne
  have hy : y≠0 := by intro e;apply h.ne;rw [e];simp
  obtain ⟨a,ha⟩ := finite v hx
  obtain ⟨b,hb⟩ := finite v hy
  refine ⟨a,b,ha,hb,?_,ha.two_point hb h₁⟩
  simpa only [Nat.cast_ofNat] using (ha.mul (hb.pow 3)).unique h

theorem finite_depth (s : Scale v a b) (hf : Poles.fibre W J)
    (hj : Eqv v J m) (hm : 0≤m) (hw : Eqv v W w) : 0≤w ∧ w≤2*b := by
  have l := s.c64.mul hj |>.mul (hw.pow 3)
  rw [Nat.cast_ofNat,← show (W-1)*(9-W)^3=64*J*W^3 from hf] at l
  have hb := s.hb
  have ha := s.ha
  constructor
  · by_contra! h
    have h₁ := hw.sub (val_one v) h
    have h₂ := hw.sub_right s.nine.ge (by linarith)
    have hh := (h₁.mul (h₂.pow 3)).unique l
    rw [Nat.cast_ofNat] at hh;linarith
  · by_contra! h
    have h₁ := (val_one v).sub_right hw.ge (by linarith)
    have h₂ := s.nine.sub hw h
    have hh := (h₁.mul (h₂.pow 3)).unique l
    rw [Nat.cast_ofNat] at hh;linarith

theorem fibre_unit (s : Scale v a 0) (hf : Poles.fibre W J)
    (hj : Eqv v J m) (hm : 0≤m) : Eqv v W 0 := by
  have hn : W≠0 := by
    intro h
    have h' : -(9:K)^3=0 := by simpa [Poles.fibre,h] using hf
    exact (neg_ne_zero.mpr (pow_ne_zero 3 s.nine.ne)) h'
  obtain ⟨w,hw⟩ := finite v hn
  obtain ⟨h₁,h₂⟩ := finite_depth s hf hj hm hw
  exact hw.shift (by linarith)

theorem centre_data (s : Scale v a b) (hf : Poles.fibre W J)
    (hj : Eqv v J m) (hw : Eqv v W 0) :
    ∃ r t, Eqv v (W-1) r ∧ Eqv v (9-W) t ∧ r+3*t=6*a+m ∧
      ((r=t ∧ r≤3*a) ∨ (r=3*a ∧ r<t) ∨ (t=3*a ∧ t<r)) := by
  have h := (s.c64.mul hj).mul (hw.pow 3)
  rw [← show (W-1)*(9-W)^3=64*J*W^3 from hf,mul_zero,add_zero] at h
  have h₁ : Eqv v ((W-1)+(9-W)) (3*a) := by
    rw [show W-1+(9-W)=(2:K)^3 by ring]
    simpa only [Nat.cast_ofNat] using s.two.pow 3
  exact pair_data h h₁

theorem dyadic_centre (s : Scale v 1 0) (hf : Poles.fibre W J)
    (hj : Eqv v J m) (hm : 0≤m) (hl : m≤6) :
    Eqv v (W-1) ((6+m)/4) := by
  obtain ⟨r,t,hr,_,he,hs⟩ := centre_data s hf hj (fibre_unit s hf hj hm)
  apply hr.shift
  rcases hs with h|h|h <;> linarith

theorem sign_data (h : Eqv v (T^2-1) d) (h₂ : Eqv v 2 a) :
    ∃ r t, Eqv v (T-1) r ∧ Eqv v (T+1) t ∧ r+t=d ∧
      ((r=t ∧ r≤a) ∨ (r=a ∧ r<t) ∨ (t=a ∧ t<r)) := by
  rw [show T^2-1=(T-1)*(T+1) by ring] at h
  obtain ⟨r,hr⟩ := finite v (left_ne_zero_of_mul h.ne)
  obtain ⟨t,ht⟩ := finite v (right_ne_zero_of_mul h.ne)
  refine ⟨r,t,hr,ht,(hr.mul ht).unique h,hr.neg.two_point ht ?_⟩
  rw [show -(T-1)+(T+1)=2 by ring];exact h₂

theorem sign_shallow (h : Eqv v (T^2-1) d) (h₂ : Eqv v 2 a) (hd : d≤2*a) :
    Eqv v (T-1) (d/2) ∧ Eqv v (T+1) (d/2) := by
  obtain ⟨r,t,hr,ht,he,hs⟩ := sign_data h h₂
  exact ⟨hr.shift (by rcases hs with h|h|h <;> linarith),
    ht.shift (by rcases hs with h|h|h <;> linarith)⟩

theorem sign_deep (h : Eqv v (T^2-1) d) (h₂ : Eqv v 2 a) (hd : 2*a<d) :
    (Eqv v (T-1) (d-a) ∧ Eqv v (T+1) a) ∨
    (Eqv v (T-1) a ∧ Eqv v (T+1) (d-a)) := by
  obtain ⟨r,t,hr,ht,he,hs⟩ := sign_data h h₂
  rcases hs with h|h|h
  · linarith
  · exact Or.inr ⟨hr.shift h.1,ht.shift (by linarith)⟩
  · exact Or.inl ⟨hr.shift (by linarith),ht.shift h.1⟩

end FC.Jet
#print axioms FC.Jet.dyadic_centre
#print axioms FC.Jet.sign_deep
