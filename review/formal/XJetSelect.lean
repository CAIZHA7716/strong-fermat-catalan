import XJetIdle

/-! A valuation-only replacement for the choice of a lifted fourth
root. Two factorizations select one of the four given roots. The
strict inequality at two follows from the original parity data. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.X
open Jet

variable {K E : Type} [Field K] [Field E] {v : Val K}
  {n A B C q : ℕ} {i t u : K} {a b c : ℝ}

def radius (q : ℕ) (a : ℝ) := a-2*e₂ q

structure Deep (v : Val K) (q : ℕ) (a : ℝ) (t : K) : Prop where
  minus : Eqv v (1-t) (radius q a)
  plus : Eqv v (1+t) (e₂ q)
  other : Eqv v (1+t^2) (e₂ q)

theorem heavy (h : Input n A B C) (ha : ν q A≠0) (ha' : ν q A≠1) :
    3+e₂ q≤ν q A := by
  rcases h.aa q with hh|hh|hh
  · exact (ha (by unfold ν Octic.m;rw [hh,Nat.cast_zero])).elim
  · exact (ha' (by unfold ν Octic.m;rw [hh.2,Nat.cast_one])).elim
  unfold e₂ Octic.e ν Octic.m
  split
  · next he =>
    norm_num
    exact_mod_cast hh.2 he
  · rw [add_zero];exact_mod_cast hh.1

theorem split_v (hv : Normal v q) (h : Eqv v (1-t^2) b) (hb : 2*e₂ q<b) :
    (Eqv v (1-t) (b-e₂ q) ∧ Eqv v (1+t) (e₂ q)) ∨
    (Eqv v (1+t) (b-e₂ q) ∧ Eqv v (1-t) (e₂ q)) := by
  rw [show 1-t^2=(1-t)*(1+t) by ring] at h
  obtain ⟨s,hs⟩ := Jet.finite v (left_ne_zero_of_mul h.ne)
  obtain ⟨r,hr⟩ := Jet.finite v (right_ne_zero_of_mul h.ne)
  have he := (hs.mul hr).unique h
  have hh : Eqv v ((1-t)+(1+t)) (e₂ q) := by rw [show 1-t+(1+t)=2 by ring];exact e₂v hv
  rcases hs.two_point hr hh with h0|h1|h2
  · linarith only [hb,he,h0.1,h0.2]
  · exact Or.inr ⟨hr.shift (by linarith only [he,h1.1]),hs.shift h1.1⟩
  · exact Or.inl ⟨hs.shift (by linarith only [he,h2.1]),hr.shift h2.1⟩

theorem split_deep (hv : Normal v q) (ha : 3+e₂ q≤a)
    (h₁ : Eqv v (1-t^2) (a-e₂ q)) (h₂ : Eqv v (1+t^2) (e₂ q)) :
    Deep v q a t ∨ Deep v q a (-t) := by
  have hh : 2*e₂ q<a-e₂ q := by linarith only [ha,Octic.e_le q]
  rcases split_v hv h₁ hh with h|h
  · exact Or.inl ⟨h.1.shift (by unfold radius;ring),h.2,h₂⟩
  · exact Or.inr ⟨by rw [sub_neg_eq_add];exact h.1.shift (by unfold radius;ring),
      by rw [←sub_eq_add_neg];exact h.2, by rw [neg_sq];exact h₂⟩

theorem choose_deep (hv : Normal v q) (hi : i^2= -1)
    (ha : 3+e₂ q≤a) (hh : Eqv v (1-t^4) a) :
    (Deep v q a t ∨ Deep v q a (-t)) ∨
    (Deep v q a (i*t) ∨ Deep v q a (-(i*t))) := by
  rw [show 4=2*2 by decide,pow_mul] at hh
  rcases split_v hv hh (by linarith only [ha,Octic.e_le q]) with h|h
  · exact Or.inl (split_deep hv ha h.1 h.2)
  · right
    have he : (i*t)^2= -(t^2) := by rw [mul_pow,hi,neg_one_mul]
    exact split_deep hv ha (by rw [he,sub_neg_eq_add];exact h.1)
      (by rw [he,←sub_eq_add_neg];exact h.2)

theorem Param.select (p : Param K A B C) (h : Input n A B C)
    (hv : Normal v q) (hq : q.Prime) (ha : 3+e₂ q≤ν q A) :
    (Deep v q (ν q A) p.t ∨ Deep v q (ν q A) (-p.t)) ∨
    (Deep v q (ν q A) (p.i*p.t) ∨ Deep v q (ν q A) (-(p.i*p.t))) := by
  have hc := (h.units hq (by linarith only [ha,Octic.e_nonneg q])).2
  exact choose_deep hv p.hi ha (by simpa [hc] using p.a4 h hv)

theorem radius_ge (ha : 3+e₂ q≤a) : 2≤radius q a := by
  unfold radius;linarith only [ha,Octic.e_le q]

theorem deep_log (ha : 3+e₂ q≤a)
    (ht : Deep v q a t) (j : Lift v E) (hl : Log j (1-t^4) (-1)) :
    Log j (1-t) (-1) := by
  apply Log.improve
  intro d hd ld
  let b := min (-1) (radius q a + d - e₂ q)
  have hb : b≤ -1 := min_le_left _ _
  have hb₀ : b≤0 := by linarith
  have hb' : b≤radius q a + d-e₂ q := min_le_right _ _
  have h₁ : b+e₂ q≤0 := by linarith only [hb,Octic.e_le q]
  have hd' : Reg j (1-t) (b+e₂ q) :=
    ld.reg ht.minus (by linarith only [radius_ge ha]) (by linarith)
  have dt : Reg j t (b+e₂ q) := by
    simpa using (reg_one j h₁).sub hd' h₁
  have l1 := ((reg_one j h₁).add dt h₁).log ht.plus
  have l2 := ((reg_one j h₁).add (dt.pow h₁ 2) h₁).log ht.other
  have ll : Log j ((1+t)*(1+t^2)) b := (l1.down (by linarith)).mul
    (l2.down (by linarith)) ht.plus.ne ht.other.ne hb₀
  rw [show 1-t^4=(1+t)*(1+t^2)*(1-t) by ring] at hl
  have ht' : d<b := lt_min hd (by linarith only [radius_ge ha,Octic.e_le q])
  exact ⟨b,ht',(hl.down hb).cancel ll (mul_ne_zero ht.plus.ne ht.other.ne) ht.minus.ne hb₀⟩

end FC.Fibre.X
#print axioms FC.Fibre.X.Param.select
#print axioms FC.Fibre.X.deep_log
