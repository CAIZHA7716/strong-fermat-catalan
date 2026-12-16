import XJetDiff

/-! The two low dyadic cases, odd unmeasured primes and the unit
X branch at three. Both signs of the rational input are covered. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.X
open Jet

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
  {n A B C q : ℕ} {i t u ζ : K} {d : ℝ}

theorem unit_part (ha : Ge v i 0) (hb : Ge v t 0) (hp : Eqv v (i*t) 0) :
    Eqv v i 0 := by
  have hl : v i≤v (i*t) := by rw [v.map_mul];exact le_add_of_nonneg_right hb
  exact le_antisymm (hl.trans (Eq.le hp)) ha

theorem unit_quad (ht : Ge v t 0) (h4 : Eqv v (1-t^4) 0) :
    Eqv v (1-t) 0 ∧ Eqv v (1+t) 0 := by
  have hpm : Eqv v ((1-t)*(1+t)) 0 := by
    apply unit_part (t:=1+t^2)
    · exact (((val_one v).ge.sub ht).mul ((val_one v).ge.add ht)).down (by norm_num)
    · exact (val_one v).ge.add (by simpa using ht.pow 2)
    · rw [show (1-t)*(1+t)*(1+t^2)=1-t^4 by ring];exact h4
  exact ⟨unit_part ((val_one v).ge.sub ht) ((val_one v).ge.add ht) hpm,
    unit_part ((val_one v).ge.add ht) ((val_one v).ge.sub ht) (by rw [mul_comm];exact hpm)⟩

theorem i_side (hv : Normal v q) (hi : i^2= -1) : Eqv v (1-i) (e₂ q/2) := by
  have hh : Eqv v ((1-i)^2) (e₂ q) := by
    rw [show (1-i)^2= -(2*i) by linear_combination hi]
    simpa using ((e₂v hv).mul (Octic.val_i v hi)).neg
  simpa using hh.root (by decide)

theorem unit_cube (hu : Eqv v u 0) (h3 : Eqv v (1-u^3) 0) : Eqv v (1-u) 0 := by
  refine unit_part (t:=1+u+u^2) ((val_one v).ge.sub hu.ge)
    (((val_one v).ge.add hu.ge).add (by simpa using (hu.pow 2).ge)) ?_
  rw [show (1-u)*(1+u+u^2)=1-u^3 by ring]
  exact h3

namespace Param
variable (p : Param K A B C)

theorem R_unit (h1 : Eqv v (1-p.t) d) (h2 : Eqv v (1+p.t) d) : Eqv v p.R 0 := by
  simpa [R] using ((Octic.val_i v p.hi).mul h2).div h1

theorem unit_at_three (h : Input n A B C) (hv : Normal v 3)
    (ha : ν 3 A=0) (hc : ν 3 C=0) (he : u^3=p.R) : Eqv v (1-u) 0 := by
  have ht : Ge v p.t 0 := (p.tVal h hv).ge.down
    (by linarith only [hc,Octic.m_nonneg 3 B])
  have hq : Eqv v (1-p.t^4) 0 := by simpa [ha,hc] using p.a4 h hv
  obtain ⟨h1,h2⟩ := unit_quad ht hq
  have hi : Ge v p.rot.t 0 := by
    change Ge v (p.i*p.t) 0
    simpa using (Octic.val_i v p.hi).ge.mul ht
  have hi' : Eqv v (1-p.rot.t^4) 0 := by simpa [ha,hc] using p.rot.a4 h hv
  have hw : Eqv v (1-p.i*p.t) 0 := (unit_quad hi hi').1
  have hm : Eqv v (1-p.i) 0 := by simpa [e₂,Octic.e] using i_side hv p.hi
  have hu : Eqv v (u^3) 0 := by rw [he];exact p.R_unit h1 h2
  have hh : (1-u^3)*(1-p.t)=(1-p.i)*(1-p.i*p.t) := by
    rw [he,R,sub_mul,div_mul_cancel₀ _ h1.ne]
    linear_combination -p.t*p.hi
  have hx := hm.mul hw
  rw [←hh] at hx
  have hy := hx.div h1
  rw [mul_div_cancel_right₀ _ h1.ne] at hy
  exact unit_cube (by simpa using hu.root (by decide)) (by simpa using hy)

variable [CharZero K]

theorem use_unit (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (hz : ζ^2+ζ+1=0) (he : u^3=p.R) (hu : Eqv v p.R 0)
    (h3 : q=3 → Eqv v (1-u) 0) (hd : 0≤d) (dr : Diff j p.R (-d)) :
    InChart j ζ (ζ^2) u (d+e₃ q/2) := by
  have h1 : Eqv v (u^3) 0 := by rw [he];exact hu
  have hx : Eqv v u 0 := by simpa using h1.root (by decide)
  have ll : Log j (u^3) (-d) := by rw [he];simpa using dr.log hu
  have dd := (ll.root hx.ne (e₃v hv) (by linarith)).diff hx.ge
  apply chart_of_diff (normal_at hv) (rational_law j hv hq) (eisen hz) hx.ge h3 dd
  · unfold e₃;linarith
  · unfold e₃;linarith

theorem idle_side (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (hz : ζ^2+ζ+1=0) (he : u^3=p.R) (ha : ν q A=0) (hc : ν q C=0) :
    InChart j ζ (ζ^2) u (baseLoss n q+e₃ q/2) := by
  have ht : Ge v p.t 0 := (p.tVal h hv).ge.down
    (by linarith only [hc,Octic.m_nonneg q B])
  have hq' : Eqv v (1-p.t^4) 0 := by simpa [ha,hc] using p.a4 h hv
  obtain ⟨h1,h2⟩ := unit_quad ht hq'
  have h₁ := base_le n q
  have h₀ : 0≤e₂ q := Octic.e_nonneg q
  have h3 : q=3 → Eqv v (1-u) 0 := by
    intro h3;subst q;exact p.unit_at_three h hv ha hc he
  exact p.use_unit hv hq j hz he (p.R_unit h1 h2) h3 (h₀.trans h₁)
    (p.r_diff hv j ht h1 h₀ (by linarith) h₁ (by linarith) (p.dt_base h hv hq j hc))

theorem idle (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (hz : ζ^2+ζ+1=0) (he : u^3=p.R) (ha : ν q A=0) :
    InChart j ζ (ζ^2) u (baseLoss n q+e₃ q/2) := by
  rcases split_orders hq h.hp.2.2.2.2.2.1 with hb|hc
  · exact (p.swap h).idle_side h.swap hv hq j hz (by rw [p.swap_R h];exact he) ha hb
  · exact p.idle_side h hv hq j hz he ha hc

omit [CharZero K] in
theorem quarter (h : Input n A B C) (hv : Normal v 2) (ha : ν 2 A=1) :
    Eqv v (1-p.t) (1/4) ∧ Eqv v (1+p.t) (1/4) := by
  have hc := (h.units Nat.prime_two (by linarith only [ha])).2
  have h4 : Eqv v (p.t^4-1) 1 := by
    rw [←neg_sub]
    simpa [ha,hc] using (p.a4 h hv).neg
  have h2 : Eqv v 2 1 := e₂v hv
  rw [show 4=2*2 by decide,pow_mul] at h4
  have h₁ := (Octic.split_half h2 (by norm_num) h4).1
  have h₂ : Eqv v (p.t^2-1) (1/2) := by rw [←neg_sub];exact h₁.neg
  have hs := Octic.split_half h2 (by norm_num) h₂
  rwa [show (1:ℝ)/2/2=1/4 by norm_num] at hs

theorem low (h : Input n A B C) (hv : Normal v 2) (j : Lift v E)
    (hz : ζ^2+ζ+1=0) (he : u^3=p.R) (ha : ν 2 A=1) :
    InChart j ζ (ζ^2) u (3/2) := by
  obtain ⟨hb,hc⟩ := h.units Nat.prime_two (by linarith only [ha])
  obtain ⟨h1,h2⟩ := p.quarter h hv ha
  have ht : Ge v p.t 0 := (p.tVal h hv).ge.down (by linarith only [hb,hc])
  have dt : Diff j p.t (-2) := by simpa [e₂,Octic.e] using p.dt_unit h hv j hb hc
  have dr : Diff j p.R (-(3/2)) :=
    p.r_diff hv j ht h1 (by norm_num [e₂,Octic.e]) (by norm_num)
      (by norm_num [e₂,Octic.e]) (by norm_num [e₂,Octic.e]) dt
  simpa [e₃] using p.use_unit hv Nat.prime_two j hz he (p.R_unit h1 h2) (by simp)
    (by norm_num : (0:ℝ)≤3/2) dr

end Param
end FC.Fibre.X
#print axioms FC.Fibre.X.Param.idle
#print axioms FC.Fibre.X.Param.low
