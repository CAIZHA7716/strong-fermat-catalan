import FlagRatio

/-! From contact with a sixth root of unity to one of the actual
integral rational charts. The two denominators are handled by one
determinant calculation. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x y z ω : K} {a b c d e k : ℝ} {l : Bool}

def Located (j : Lift v E) (z x : K) (l : Bool) (c d : ℝ) : Prop :=
  ∃ y, Flag z x l y ∧ Eqv v y c ∧ Diff j y d

theorem choose_flag (hz : z^2+z+1=0) (hw : ω^3=eps l)
    (a₀ : Ge v (-2) 0)
    (horizontal : ∀ r, Ge v r 0 → z-z^2*ω=r*(1-ω) →
      ∃ y, XDir (1-x) (z-z^2*x) r y ∧ Eqv v y c ∧ Diff j y d)
    (vertical : ∀ r, Ge v r 0 → 1-ω=r*(z-z^2*ω) →
      ∃ y, YDir (1-x) (z-z^2*x) r y ∧ Eqv v y c ∧ Diff j y d) :
    Located j z x l c d := by
  have h := root3_cases hz hw
  cases l
  · simp only [eps,Bool.false_eq_true,ite_false,one_mul] at h
    rcases h with h|h|h <;> subst ω
    · obtain ⟨y,hy,hv,hd⟩ := vertical 0 (Ge.zero v _) (by ring)
      exact ⟨y,Or.inl hy,hv,hd⟩
    · obtain ⟨y,hy,hv,hd⟩ := horizontal (-1) (val_one v).neg.ge (by linear_combination -(z-1)*hz)
      exact ⟨y,Or.inr (Or.inl hy),hv,hd⟩
    · obtain ⟨y,hy,hv,hd⟩ := horizontal 0 (Ge.zero v _) (by linear_combination -(z^2-z)*hz)
      exact ⟨y,Or.inr (Or.inr hy),hv,hd⟩
  · simp only [eps,ite_true,neg_one_mul] at h
    rcases h with h|h|h <;> subst ω
    · obtain ⟨y,hy,hv,hd⟩ := vertical (-2) a₀ (by linear_combination 2*hz)
      exact ⟨y,Or.inl hy,hv,hd⟩
    · obtain ⟨y,hy,hv,hd⟩ := horizontal 1 (val_one v).ge (by linear_combination (z-1)*hz)
      exact ⟨y,Or.inr (Or.inl hy),hv,hd⟩
    · obtain ⟨y,hy,hv,hd⟩ := horizontal (-2) a₀ (by linear_combination (z^2-z+2)*hz)
      exact ⟨y,Or.inr (Or.inr hy),hv,hd⟩

theorem chart_from_root (s : Scale v a b) (h3 : b=0 ∨ (b=1 ∧ a=0))
    (hz : z^2+z+1=0) (hw : ω^3=eps l)
    (hdz : Diff j z (-(b/2))) (hdw : Diff j (z^2) (-(b/2))) (hdω : Diff j ω (-(b/2)))
    (hc : 1≤k) (hck : k≤c) (hx : Eqv v (x-ω) c) (hl : Log j (x-ω) (-k)) :
    Located j z x l (b/2+c-2*feeAt b l) (b/2+c-2*feeAt b l-k) := by
  have he := eisen hz
  have h₁ := cube_unit v he.left
  have h₂ := cube_unit v he.right
  have hb := s.hb
  have hB : b≤1 := by linarith only [s.ha,s.sum]
  have h0 : -(b/2)≤0 := by linarith
  have hp : 0< c := by linarith
  have hvω := root_unit v hw
  have hvx : Eqv v x 0 := by simpa only [add_sub_cancel] using hvω.add_ge hx.ge hp
  have hdx := ((hl.diff hx.ge).down (by linarith : -(b/2)≤c+ -k)).add hdω
    (hx.ge.down hp.le) hvω.ge h0
  rw [sub_add_cancel] at hdx
  have hdX := ((diff_one j).down h0).sub hdx (val_one v).ge hvx.ge h0
  have hdX' := ((diff_one j).down h0).sub hdω (val_one v).ge hvω.ge h0
  have hdY := hdz.sub (hdw.mul hdx h₂.ge hvx.ge h0)
    h₁.ge ((h₂.mul hvx).ge.down (by simp)) h0
  have hdY' := hdz.sub (hdw.mul hdω h₂.ge hvω.ge h0)
    h₁.ge ((h₂.mul hvω).ge.down (by simp)) h0
  have hmin := target_min s hz h3 hw
  have hv := he.rho s
  have hr := (hdz.sub hdw h₁.ge h₂.ge h0).log hv
  have hr' := (hr.down (show -k≤ -(b/2)-b/2 by linarith)).mul hl hv.ne hx.ne (by linarith)
  have hd := hv.mul hx
  let D := (1-x)*(z-z^2*ω)-(1-ω)*(z-z^2*x)
  have hD : D= -((z-z^2)*(x-ω)) := by unfold D;ring
  have hvD : Eqv v D (b/2+c) := by rw [hD];exact hd.neg
  have hlD : Log j D (-k) := by rw [hD];exact log_minus hr' hd.ne (by linarith)
  have he' : feeAt b l≤b/2 := by unfold feeAt;split <;> linarith
  have he₁ : feeAt b l<c := by linarith
  have he₂ : b/2+feeAt b l≤k := by linarith
  refine choose_flag hz hw (s.two.neg.ge.down s.ha) ?_ ?_
  · intro r gr hr
    have near : Ge v (1-x-(1-ω)) c := by rw [show 1-x-(1-ω)= -(x-ω) by ring];exact hx.neg.ge
    exact flag_div hmin gr hr near he₁ hdX hdX' hvD hlD he₂ (by linarith)
  · intro r gr hr
    have near : Ge v (z-z^2*x-(z-z^2*ω)) c := by
      rw [show z-z^2*x-(z-z^2*ω)= -(z^2*(x-ω)) by ring]
      exact (h₂.mul hx).neg.ge.down (by simp)
    have heq : (z-z^2*x)*(1-ω)-(z-z^2*ω)*(1-x) = (z-z^2)*(x-ω) := by ring
    rw [min_comm] at hmin
    rw [← heq] at hd hr'
    exact flag_div hmin gr hr near he₁ hdY hdY' hd hr' he₂ (by linarith)

end FC.Jet
#print axioms FC.Jet.chart_from_root
