import FlagRoot

/-! Normalization of the row at a target, followed by a quotient
which keeps the full positive depth of the derivative. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x y z ω A B A' B' r : K} {a b c d e k : ℝ} {l : Bool}

theorem Ge.unit_of_mul (hx : Ge v x 0) (hy : Ge v y 0) (hxy : Eqv v (x*y) 0) :
    Eqv v x 0 := by
  by_contra h
  obtain ⟨d,hd,hh⟩ := Eqv.of_ge hx h
  linarith only [(hh.mul hy).bound hxy,hd]

theorem target_min (s : Scale v a b) (hz : z^2+z+1=0)
    (h3 : b=0 ∨ (b=1 ∧ a=0)) (hw : ω^3=eps l) :
    min (v (1-ω)) (v (z-z^2*ω))=↑(feeAt b l) := by
  have ew := root_unit v hw
  have ez := eisen hz
  have hz2 := cube_unit v ez.right
  have hr := ez.rho s
  have hp := s.hb
  have hA : Ge v (1-ω) (feeAt b l) := by
    cases l
    · change Ge v (1-ω) (b/2)
      rcases root3_cases hz hw with h|h|h
      · rw [h];change Ge v (1-1) _;rw [sub_self];exact Ge.zero _ _
      · change ω=1*z at h;rw [h,one_mul];exact (third_gap s hz).1.ge
      · change ω=1*z^2 at h;rw [h,one_mul];exact (third_gap s hz).2.ge
    · exact (val_one v).ge.sub ew.ge
  have hf : feeAt b l≤b/2 := by unfold feeAt;split <;> linarith
  have hB := (hr.ge.down hf).add ((hz2.ge.mul hA).down (by linarith))
  rw [show z-z^2+z^2*(1-ω)=z-z^2*ω by ring] at hB
  apply le_antisymm _ (le_min hA hB)
  by_cases h : feeAt b l=b/2
  · rw [h]
    have hu : min (v (1-ω)) (v (z-z^2*ω)) ≤ v (z-z^2*ω-z^2*(1-ω)) := by
      apply v.map_le_sub (min_le_right _ _)
      rw [v.map_mul,show v (z^2)=↑(0:ℝ) from hz2,WithTop.coe_zero,zero_add]
      exact min_le_left _ _
    rw [show z-z^2*ω-z^2*(1-ω)=z-z^2 by ring] at hu
    exact hu.trans (Eq.le hr)
  cases l
  · exact (h rfl).elim
  change ω^3= -1 at hw
  change (0:ℝ)≠b/2 at h
  have ha : a=0 := (h3.resolve_left (by intro h';apply h;rw [h',zero_div])).2
  have hh : Ge v (1+ω+ω^2) 0 :=
    ((val_one v).ge.add ew.ge).add ((ew.pow 2).ge.down (by simp))
  have hu : Eqv v ((1-ω)*(1+ω+ω^2)) 0 := by
    rw [show (1-ω)*(1+ω+ω^2)=2 by linear_combination -hw]
    exact s.two.shift ha
  exact (min_le_left _ _).trans (Eq.le (Ge.unit_of_mul hA hh hu))

theorem log_minus (h : Log j x (-k)) (hx : x≠0) (hk : 0≤k) :
    Log j (-x) (-k) := by
  have h₁ := ((diff_one j).neg (val_one v).ge le_rfl).log (val_one v).neg
  rw [← neg_one_mul]
  exact (h₁.down (by linarith)).mul h (neg_ne_zero.mpr one_ne_zero) hx (by linarith)

theorem flag_div (hmin : min (v A') (v B')=↑e) (hr : Ge v r 0)
    (hline : B'=r*A') (hnear : Ge v (A-A') c) (he : e<c)
    (hA : Diff j A (-(b/2))) (hA' : Diff j A' (-(b/2)))
    (hdet : Eqv v (A*B'-A'*B) (b/2+c)) (hlog : Log j (A*B'-A'*B) (-k))
    (hk : b/2+e≤k) (hk' : 0≤k) :
    ∃ y, XDir A B r y ∧ Eqv v y (b/2+c-2*e) ∧ Diff j y (b/2+c-2*e-k) := by
  have hle : v A'≤v B' := by rw [hline,v.map_mul];exact le_add_of_nonneg_left hr
  have h' : Eqv v A' e := by rw [min_eq_left hle] at hmin;exact hmin
  have h : Eqv v A e := by simpa only [add_sub_cancel] using h'.add_ge hnear he
  have hv := h.mul h'
  have hd := (hdet.div hv).shift (show b/2+c-(e+e)=b/2+c-2*e by ring)
  have hd' := ((hA.log h).down (show -k≤ -(b/2)-e by linarith)).mul
    ((hA'.log h').down (by linarith)) h.ne h'.ne (by linarith)
  have hl := hlog.div hd' hdet.ne hv.ne (by linarith)
  refine ⟨_,⟨h.ne,?_⟩,hd,(hl.diff hd.ge).down (by linarith)⟩
  rw [hline]
  field_simp [h.ne,h'.ne]

end FC.Jet
#print axioms FC.Jet.target_min
#print axioms FC.Jet.flag_div
