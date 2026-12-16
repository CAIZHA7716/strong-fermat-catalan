import GaussianBridgeContact

/-! At a good active place the short/long direction and the contact
depth are forced by the equations. This is a determinant calculation,
before invoking any first-coefficient estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.Gauss

variable {K : Type} [Field K] {x y z q : ℕ} {v : Val K}
def lineMin (v : Val K) (ζ t : K) :=
  min (v (1-t)) (v (ζ-ζ^2*t))
def det (ζ u t : K) := (1-u)*(ζ-ζ^2*t)-(1-t)*(ζ-ζ^2*u)
def Touch (f : Frame K x z) (v : Val K) (a : K) (d : ℝ) :=
  ∃ ω : K, ω^3=a ∧ v (f.U-ω)=↑d ∧ v (det f.ζ f.U ω)=↑d ∧
    lineMin v f.ζ f.U = ↑(0:ℝ) ∧ lineMin v f.ζ ω = ↑(0:ℝ)

theorem unit_three (hv : At v q) (h3 : q≠3) : v 3=↑(0:ℝ) := by
  have h := hv 3 (by decide)
  rw [Nat.prime_three.factorization,Finsupp.single_apply,ite_eq_right (Ne.symm h3)] at h
  simpa using h

theorem unit_gap (hv : At v q) (h3 : q≠3) {ζ : K} (hz : ζ^2+ζ+1=0) :
    v (ζ-ζ^2)=↑(0:ℝ) := by
  have e : (ζ-ζ^2)^2= -3 := by linear_combination (ζ^2-3*ζ+3)*hz
  have g : v ((ζ-ζ^2)^2)=↑(0:ℝ) := by rw [e,v.map_neg,unit_three hv h3]
  simpa using val_root (by decide : 0<2) g

theorem unit_line (hv : At v q) (h3 : q≠3) {ζ t : K}
    (hz : ζ^2+ζ+1=0) (ht : v t = ↑(0:ℝ)) :
    lineMin v ζ t = ↑(0:ℝ) := by
  have h1 : v 1=↑(0:ℝ) := v.map_one
  have hζ := val_zeta v hz
  have hζ' : v (ζ^2)=↑(0:ℝ) := by simpa using valpow v hζ 2
  have hζt : v (ζ^2*t)=↑(0:ℝ) := by rw [v.map_mul,hζ',ht,←WithTop.coe_add,zero_add]
  apply le_antisymm
  · have h := v.map_sub (ζ-ζ^2*t) (ζ^2*(1-t))
    rw [v.map_mul,hζ',WithTop.coe_zero,zero_add,
      show ζ-ζ^2*t-ζ^2*(1-t)=ζ-ζ^2 by ring,unit_gap hv h3 hz,min_comm] at h
    exact h
  · exact le_min (v.map_le_sub h1.ge ht.ge) (v.map_le_sub hζ.ge hζt.ge)

theorem contact_root (hv : At v q) (h3 : q≠3) {T ω : K} {d : ℝ}
    (hω : v ω=↑(0:ℝ)) (hne : ↑(0:ℝ)<v (T-ω)) (hval : v (T^3-ω^3)=↑d) :
    v (T-ω)=↑d := by
  have hv3 := unit_three hv h3
  have h3ω : v (3*ω)=↑(0:ℝ) := by rw [v.map_mul,hv3,hω,←WithTop.coe_add,zero_add]
  have h3ω' : v (3*ω^2)=↑(0:ℝ) := by
    rw [v.map_mul,hv3,valpow v hω 2,←WithTop.coe_add,mul_zero,zero_add]
  have h1 : v (3*ω+(T-ω))=↑(0:ℝ) := by rw [v.map_add_eq_of_lt_left
    (show v (3*ω)<v (T-ω) from h3ω.trans_lt hne),h3ω]
  have h2 : v (3*ω^2) < v ((T-ω)*(3*ω+(T-ω))) := by
    rw [h3ω',v.map_mul,h1,WithTop.coe_zero,add_zero];exact hne
  rw [show T^3-ω^3=(T-ω)*(3*ω^2+(T-ω)*(3*ω+(T-ω))) by ring,
    v.map_mul,v.map_add_eq_of_lt_left h2,h3ω',WithTop.coe_zero,add_zero] at hval
  exact hval

theorem pick_short {ζ T : K} (hz : ζ^2+ζ+1=0) (h : ↑(0:ℝ)<v (T^3-1)) :
    ∃ ω : K, ω^3=1 ∧ ↑(0:ℝ)<v (T-ω) := by
  have e : ζ^3=1 := by linear_combination (ζ-1)*hz
  have F : T^3-1=(T-1)*(T-ζ)*(T-ζ^2) := by
    have h' : (T-ζ)*(T-ζ^2)=T^2+T+1 := by linear_combination -T*hz+e
    rw [mul_assoc,h'];ring
  rw [F,v.map_mul,v.map_mul] at h
  rcases lt_or_ge (↑(0:ℝ) : WithTop ℝ) (v (T-1)) with h₀|h₀
  · exact ⟨1,one_pow _,h₀⟩
  rcases lt_or_ge (↑(0:ℝ) : WithTop ℝ) (v (T-ζ)) with h₁|h₁
  · exact ⟨ζ,e,h₁⟩
  rcases lt_or_ge (↑(0:ℝ) : WithTop ℝ) (v (T-ζ^2)) with h₂|h₂
  · exact ⟨ζ^2,by rw [pow_right_comm,e,one_pow],h₂⟩
  exfalso
  exact h.not_ge (by simpa using add_le_add (add_le_add h₀ h₁) h₂)

theorem has_touch (f : Frame K x z) (hv : At v q) (h3 : q≠3)
    {a : K} {d : ℝ} (hd : 0<d) (ha : a=1 ∨ a= -1) (ht : v (f.U^3-a)=↑d) :
    Touch f v a d := by
  have h₀ : ↑(0:ℝ)<v (f.U^3-a) := by rw [ht,WithTop.coe_lt_coe];exact hd
  have hw : ∃ ω : K, ω^3=a ∧ ↑(0:ℝ)<v (f.U-ω) := by
    rcases ha with rfl|rfl
    · exact pick_short f.hz h₀
    · have h : ↑(0:ℝ)<v ((-f.U)^3-1) := by
        rw [show (-f.U)^3-1= -(f.U^3- -1) by ring,v.map_neg]
        exact h₀
      obtain ⟨ω,e,hω⟩ := pick_short f.hz h
      exact ⟨-ω,by rw [show (-ω)^3= -(ω^3) by ring,e],
        by rw [show f.U- -ω= -(-f.U-ω) by ring,v.map_neg];exact hω⟩
  obtain ⟨ω,e,hω⟩ := hw
  have hvω : v ω=↑(0:ℝ) := by
    have h : v (ω^3)=↑(0:ℝ) := by rw [e];rcases ha with rfl|rfl <;> simp
    simpa using val_root (by decide : 0<3) h
  have hvu : v f.U=↑(0:ℝ) := by
    have h := v.map_add_eq_of_lt_right (show v ω < v (f.U-ω) from hvω.trans_lt hω)
    rwa [sub_add_cancel,hvω] at h
  have hdepth := contact_root hv h3 hvω hω (show v (f.U^3-ω^3)=↑d by rw [e,ht])
  refine ⟨ω,e,hdepth,?_,unit_line hv h3 f.hz hvu,unit_line hv h3 f.hz hvω⟩
  rw [show det f.ζ f.U ω= -((f.ζ-f.ζ^2)*(f.U-ω)) by unfold det;ring,
    v.map_neg,v.map_mul,unit_gap hv h3 f.hz,hdepth,←WithTop.coe_add,zero_add]

variable [CharZero K]

theorem short_touch (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (h2 : q≠2) (h3 : q≠3) {m : ℝ}
    (hb : ord v (B x z f.ι)=m) (hc : ord v (C x z f.ι)=0) (hm : 0<m) :
    Touch f v 1 (m/2) := by
  have hr := val_r hp he f v
  rw [hb,hc,sub_zero] at hr
  have hv1 : v 1=↑(0:ℝ) := v.map_one
  have ht : v 1<v f.r := by rw [hv1,hr,WithTop.coe_lt_coe];linarith
  have hd : v (1-f.r)=↑(0:ℝ) := by rw [v.map_sub_eq_of_lt_left ht,hv1]
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have e : v ((f.U^3-1)*(1-f.r))=↑(m/2) := by
    rw [show (f.U^3-1)*(1-f.r)=2*f.r by linear_combination f.eqn hz,
      v.map_mul,val_two hv,ite_eq_right h2,hr,←WithTop.coe_add,zero_add]
  exact has_touch f hv h3 (by positivity) (Or.inl rfl) (by simpa using val_cancel e hd)

theorem long_touch (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (h2 : q≠2) (h3 : q≠3) {m : ℝ}
    (hb : ord v (B x z f.ι)=0) (hc : ord v (C x z f.ι)=m) (hm : 0<m) :
    Touch f v (-1) (m/2) := by
  have hr := val_r hp he f v
  rw [hb,hc,zero_sub] at hr
  have hv1 : v 1=↑(0:ℝ) := v.map_one
  have ht : v f.r<v 1 := by rw [hv1,hr,WithTop.coe_lt_coe];linarith
  have hd : v (1-f.r)=↑(-m/2) := by rw [v.map_sub_eq_of_lt_right ht,hr]
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have e : v ((f.U^3- -1)*(1-f.r))=↑(0:ℝ) := by
    rw [show (f.U^3- -1)*(1-f.r)=2 by linear_combination f.eqn hz,
      val_two hv,ite_eq_right h2]
  exact has_touch f hv h3 (by positivity) (Or.inr rfl)
    (by rw [val_cancel e hd,show 0- -m/2=m/2 by ring])

end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.short_touch
#print axioms FC.Fibre.Gauss.long_touch
