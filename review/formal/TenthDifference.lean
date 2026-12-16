import TenthSplit

/-! Retain the product of the original factors in the splitting lemma.
This lets the very same reduced-height bound control all signs. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FC.Tenth
open Factors
variable {a b c r s : ℕ}

theorem split_product {x t y n : ℕ} (hx : 0<x) (ht : 0<t) (hy : 0<y^n)
    (cop : x.Coprime t) (he : x^2+y^n=t^2 ∨ t^2+y^n=x^2) :
    ∃ g d e u v, Pair n t g d e u v ∧ g^2*d*e=y^n := by
  let D := x+t
  let E := max x t - min x t
  let g := D.gcd E
  let d := D/g
  let e := E/g
  have hneq : x≠t := by intro h; rw [h] at he; omega
  have hD : 0<D := by unfold D; omega
  have hE : 0<E := by unfold E; omega
  have hprod : D*E=y^n := by
    unfold D E
    rcases lt_or_gt_of_ne hneq with h|h
    · rw [max_eq_right h.le,min_eq_left h.le]
      have hh : x^2+y^n=t^2 := by
        have := Nat.pow_le_pow_left h.le 2
        omega
      have htx := Nat.sub_add_cancel h.le
      have h1 : (x+t)*(t-x) + (x+t)*x = (x+t)*t := by rw [← Nat.mul_add,htx]
      nlinarith only [hh,h1]
    · rw [max_eq_left h.le,min_eq_right h.le]
      have hh : t^2+y^n=x^2 := by
        have := Nat.pow_le_pow_left h.le 2
        omega
      have hxt := Nat.sub_add_cancel h.le
      have h1 : (x+t)*(x-t) + (x+t)*t = (x+t)*x := by rw [← Nat.mul_add,hxt]
      nlinarith only [hh,h1]
  have gd : g ∣ D := Nat.gcd_dvd_left _ _
  have ge : g ∣ E := Nat.gcd_dvd_right _ _
  have h1 := Nat.dvd_add gd ge
  have h2 := Nat.dvd_sub gd ge
  have hg : g ∣ 2 := by
    have hh : g ∣ (2*x).gcd (2*t) := by
      by_cases h : x<t
      · rw [show 2*x=D-E by unfold D E;omega,show 2*t=D+E by unfold D E;omega]
        exact Nat.dvd_gcd h2 h1
      · rw [show 2*x=D+E by unfold D E;omega,show 2*t=D-E by unfold D E;omega]
        exact Nat.dvd_gcd h1 h2
    simpa only [Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one] using hh
  have hgp : 0<g := Nat.pos_of_dvd_of_pos hg (by decide)
  have hgs : g=1 ∨ g=2 := by have := Nat.le_of_dvd (by decide) hg;omega
  have hd : g*d=D := Nat.mul_div_cancel' gd
  have he' : g*e=E := Nat.mul_div_cancel' ge
  have hde : 0<d ∧ 0<e ∧ d≠e ∧ 0<(3-g)*t ∧
      ((3-g)*t+d=e ∨ (3-g)*t+e=d ∨ d+e=(3-g)*t) ∧
      (x<t → d+e=(3-g)*t) := by
    unfold D at hd
    unfold E at he'
    rcases hgs with h|h <;> rw [h] at hd he' ⊢ <;> norm_num at hd he' ⊢ <;> omega
  have hcop : d.Coprime e := Nat.coprime_div_gcd_div_gcd hgp
  have hpre := make_primitive hde.2.2.2.1 hde.1 hde.2.1 hcop hde.2.2.2.2.1
  have eq : g^2*d*e=y^n := by
    rw [show g^2*d*e=(g*d)*(g*e) by ring,hd,he',hprod]
  rcases attach hgs hcop eq with ⟨u,v,h1,h2⟩|⟨u,v,h1,h2⟩
  · exact ⟨g,d,e,u,v,⟨hgs,h1,h2,hde.2.2.1,hpre⟩,eq⟩
  · exact ⟨g,e,d,u,v,⟨hgs,h1,h2,Ne.symm hde.2.2.1,prim23 hpre⟩,by rw [←eq];ring⟩

theorem cube_parity (r : ℕ) : r^3%2=r%2 := by
  rw [Nat.pow_mod]
  have ht := Nat.mod_lt r (by decide : 0<2)
  generalize he : r%2=x at ht ⊢
  interval_cases x <;> decide

theorem regular (h : Primitive (2*c^5) (r^3) (s^3)) (hr : s<r)
    (hb : b=r*s) : ∃ t u q, Split t u q c ∧ b ≤ t^2+u^2 := by
  have hcs : r.Coprime s := by
    have h0 : (r^3).Coprime (s^3) := h.2.2.2.2.2.1
    rwa [Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at h0
  have hs : 0<s := by have := h.2.2.1;by_contra! hn;simp [show s=0 by omega] at this
  have he := h.2.2.2.2.2.2
  obtain ⟨q,rfl⟩ : ∃ q, r=s+2*q := by
    have := cube_parity r
    have := cube_parity s
    exact ⟨(r-s)/2,by omega⟩
  have hq : 0<q := by omega
  have hcp : (s+q).Coprime q := by
    have d₁ := Nat.gcd_dvd_left (s+q) q
    have d₂ := Nat.gcd_dvd_right (s+q) q
    apply Nat.eq_one_of_dvd_one
    rw [←hcs.gcd_eq_one]
    exact Nat.dvd_gcd (by rw [show s+2*q=s+q+q by omega];exact Nat.dvd_add d₁ d₂)
      ((Nat.dvd_add_left d₂).mp d₁)
  have hsize : b≤(s+q)^2+q^2 := by rw [hb];nlinarith
  rcases he with h₁|h₁|h₁
  · have : s^3 < (s+2*q)^3 := Nat.pow_lt_pow_left hr (by decide)
    omega
  · refine ⟨q,s+q,q^2+3*(s+q)^2,⟨hq,by omega,by positivity,hcp.symm,?_,Or.inl rfl⟩,by omega⟩
    linarith only [h₁]
  refine ⟨s+q,q,(s+q)^2+3*q^2,⟨by omega,hq,by positivity,hcp,?_,Or.inl rfl⟩,hsize⟩
  linarith only [h₁]

theorem cube_nine (r : ℕ) : r^3%9=0 ∨ r^3%9=1 ∨ r^3%9=8 := by
  rw [Nat.pow_mod]
  have ht := Nat.mod_lt r (by decide : 0<9)
  generalize he : r%9=x at ht ⊢
  interval_cases x <;> decide

theorem skew_three (hp : Primitive (c^5) (2*r^3) (s^3)) : ¬3∣c := by
  intro hc
  have h9 : 9∣c^5 := (show 9∣c^2 from pow_dvd_pow_of_dvd hc 2).trans (pow_dvd_pow c (by decide))
  have h₁ := cube_nine r
  have h₂ := cube_nine s
  have h₃ := hp.2.2.2.2.2.2
  have hd : 3∣(c^5).gcd (s^3) := Nat.dvd_gcd (by omega) (by omega)
  rw [hp.2.2.2.2.1] at hd
  omega

theorem difference (hp : Primitive (a^2) (b^3) (c^10)) (hs : a^2+c^10≠b^3) :
    (∃ t u q, Split t u q c ∧ b≤t^2+u^2) ∨
    (∃ r s, Primitive (c^5) (2*r^3) (s^3) ∧ b=2*r*s) := by
  have hg : a.Coprime (c^5) := by
    have h : (a^2).Coprime (c^10) := hp.2.2.2.2.1
    rw [Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at h
    exact h.pow_right 5
  have ha : 0<a := by have := hp.1;by_contra! h;simp [show a=0 by omega] at this
  have hc : 0<c := by have := hp.2.2.1;by_contra! h;simp [show c=0 by omega] at this
  have he : a^2+b^3=(c^5)^2 ∨ (c^5)^2+b^3=a^2 := by
    have := hp.2.2.2.2.2.2
    rw [←pow_mul];norm_num;omega
  obtain ⟨g,d,e,u,v,H,prod⟩ := split_product ha (pow_pos hc 5) hp.2.1 hg he
  have h := H.prim
  have hd := H.dpow
  have hn := H.ne
  have hv := H.epow
  subst e
  have hb : b=u*v := by
    apply Nat.pow_left_injective (by decide : (3:ℕ)≠0)
    change b^3=(u*v)^3
    rw [mul_pow,←hd,prod]
  rcases H.gcdCase with he|he
  · subst g
    norm_num at hd h
    subst d
    left
    rcases lt_trichotomy u v with hl|hl|hl
    · exact regular (prim23 h) hl (hb.trans (Nat.mul_comm _ _))
    · exact (hn (by rw [hl])).elim
    exact regular h hl hb
  subst g
  norm_num at hd h
  have hdv : 2∣u := Nat.prime_two.dvd_of_dvd_pow (show 2∣u^3 by omega)
  obtain ⟨r,rfl⟩ := hdv
  rw [mul_pow] at hd
  have he : d=2*r^3 := by omega
  right
  exact ⟨r,v,he ▸ h,hb⟩

end FC.Tenth
#print axioms FC.Tenth.skew_three
#print axioms FC.Tenth.difference
