import JetPoly

/-! The square sitting over 1-J. Algebraic identities used below
are exact in the argument field. The divided variables are never
substituted into the differential rules until shown integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] [CharZero K] {v : Val K} {j : Lift v E}
    {T J : K}

def eta (T : K) := (T^4+18*T^2-27)/(8*T^3)

theorem eta_square (ht : T≠0) (h : Poles.fibre (T^2) J) :
    eta T ^ 2 = 1-J := by
  unfold eta
  unfold Poles.fibre at h
  field_simp
  linear_combination -h

theorem eta_expand (ht : T≠0) :
    5*(T-1) = eta T*T^3 + 1 - 3*(T-1)^2 - (T-1)^3/2 - (T-1)^4/8 := by
  unfold eta
  field_simp
  ring

def shift2 (T : K) := (T-1)/2
def halfEta (T : K) := (eta T+1)/2

theorem recover_T (T : K) : 1+2*shift2 T=T := by unfold shift2;ring

theorem shifted (ht : T≠0) :
    shift2 T*(shift2 T+2)^3 = halfEta T * T^3 := by
  unfold shift2 halfEta eta
  field_simp
  ring

theorem shifted_expand (ht : T≠0) :
    6*(shift2 T)^3 = halfEta T*T^3 - (shift2 T)^4 - 12*(shift2 T)^2 - 8*shift2 T := by
  linear_combination shifted ht

theorem half_eq (ht : T≠0) (h : Poles.fibre (T^2) J) :
    halfEta T*(1-halfEta T)=J/4 := by
  unfold halfEta
  linear_combination -(eta_square ht h)/4

theorem half_shift (s : Scale v 1 0) (ht : Eqv v T 0) (hc : Eqv v (T-1) (5/4)) :
    Eqv v (shift2 T) (1/4) ∧ Eqv v (halfEta T) 1 := by
  have hh : Eqv v (shift2 T) (1/4) := (hc.div s.two).shift (by norm_num)
  have h₁ := hh.mul ((hh.add_ge s.two.ge (by norm_num)).pow 3)
  rw [shifted ht.ne] at h₁
  have hv := h₁.div (ht.pow 3)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 3 ht.ne)] at hv
  exact ⟨hh,hv.shift (by norm_num)⟩

theorem half_diff (s : Scale v 1 0) (ht : Eqv v T 0) (hc : Eqv v (T-1) (5/4))
    (hf : Poles.fibre (T^2) J) (hp : Eqv v J 3)
    (hJ : Log j J (-1)) (r : RationalLaw j) :
    Diff j (halfEta T) 0 := by
  have hd := (half_shift s ht hc).2
  apply recover_small hd (by norm_num)
  rw [half_eq ht.ne hf]
  have hl : Log j (4:K) (-1) := by simpa only [Rat.cast_ofNat] using r 4 (by norm_num)
  exact ((hJ.div hl hp.ne s.four.ne (by norm_num)).diff (hp.div s.four).ge).down (by norm_num)

end FC.Jet
#print axioms FC.Jet.half_diff
#print axioms FC.Jet.eta_square
