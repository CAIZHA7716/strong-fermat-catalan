import Finite

/-! A uniform reduction of |x²−t²|=y^n. We strip the common divisor
of x+t and |x−t| and attach its square to one selected factor. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FC.Factors

structure Pair (n t g d e u v : ℕ) : Prop where
  gcdCase : g=1 ∨ g=2
  dpow : g^2*d=u^n
  epow : e=v^n
  ne : d≠e
  prim : Primitive ((3-g)*t) d e

theorem gcd_power {d e y n : ℕ} (h : d.Coprime e) (he : d*e=y^n) :
    ∃ u v, d=u^n ∧ e=v^n := by
  have hde : IsUnit (gcd d e) := Nat.isUnit_iff.mpr h.gcd_eq_one
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow hde he
  have hed : IsUnit (gcd e d) := Nat.isUnit_iff.mpr h.symm.gcd_eq_one
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow hed ((Nat.mul_comm e d).trans he)
  exact ⟨u,v,hu,hv⟩

theorem attach {g d e y n : ℕ} (hg : g=1 ∨ g=2) (h : d.Coprime e)
    (he : g^2*d*e=y^n) :
    (∃ u v, g^2*d=u^n ∧ e=v^n) ∨ (∃ u v, g^2*e=u^n ∧ d=v^n) := by
  by_cases c : g.Coprime e
  · exact Or.inl (gcd_power ((c.pow_left 2).mul_left h) he)
  have c' : g.Coprime d := by
    rcases hg with rfl|rfl
    · simp
    have ho : ¬Odd e := fun ho => c (Nat.coprime_two_left.mpr ho)
    have he2 : 2 ∣ e := by
      by_contra hn
      exact ho ⟨e/2,by omega⟩
    exact Nat.Coprime.coprime_dvd_left he2 h.symm
  right
  apply gcd_power ((c'.pow_left 2).mul_left h.symm)
  rw [← he]
  ring

theorem make_primitive {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hg : b.Coprime c) (he : a+b=c ∨ a+c=b ∨ b+c=a) : Primitive a b c := by
  rcases he with h|h|h
  · subst c
    have he' : a.gcd b = 1 := by
      have := hg.gcd_eq_one
      rw [Nat.gcd_add_self_right,Nat.gcd_comm] at this
      exact this
    exact sum_primitive ha hb he' rfl
  · subst b
    have he' : a.gcd c = 1 := by
      have := hg.symm.gcd_eq_one
      rw [Nat.gcd_add_self_right,Nat.gcd_comm] at this
      exact this
    exact prim23 (sum_primitive ha hc he' rfl)
  · subst a
    exact prim12 (prim23 (sum_primitive hb hc hg.gcd_eq_one rfl))

theorem split_exists {x t y n : ℕ} (hx : 0<x) (ht : 0<t) (hy : 0<y^n)
    (cop : x.Coprime t) (he : x^2+y^n=t^2 ∨ t^2+y^n=x^2) :
    ∃ g d e u v, Pair n t g d e u v ∧ (x^2+y^n=t^2 → d+e=(3-g)*t) := by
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
  have hrel : x^2+y^n=t^2 → x<t := by
    intro ha
    by_contra! ht'
    have := Nat.pow_le_pow_left ht' 2
    omega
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
  have hsum := fun h => hde.2.2.2.2.2 (hrel h)
  rcases attach hgs hcop eq with ⟨u,v,h1,h2⟩|⟨u,v,h1,h2⟩
  · exact ⟨g,d,e,u,v,⟨hgs,h1,h2,hde.2.2.1,hpre⟩,hsum⟩
  · exact ⟨g,e,d,u,v,⟨hgs,h1,h2,Ne.symm hde.2.2.1,prim23 hpre⟩,
      fun h => (Nat.add_comm e d).trans (hsum h)⟩

end FC.Factors
#print axioms FC.Factors.split_exists
