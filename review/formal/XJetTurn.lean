import XJetSelect
import FlagJet

/-! For the two measured branches write t=±i·t₀. Before estimating
logarithmic coefficients cancel the common factor 1∓i. Its
denominator need not be a unit at two. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Fibre.X
open Jet

variable {K E : Type} [Field K] [Field E] {v : Val K}
  {n A B C q : ℕ} {i t u ζ : K} {a : ℝ} {l : Bool}

def turn (l : Bool) (i : K) : K := if l then i else -i

theorem turn_sq (l : Bool) (hi : i^2= -1) : (turn l i)^2= -1 := by
  cases l <;> simp [turn,hi]

theorem turn_four (l : Bool) (hi : i^2= -1) : (turn l i)^4=1 := by
  rw [show 4=2*2 by decide,pow_mul,turn_sq l hi];norm_num

theorem turned_side (hv : Normal v q) (hi : i^2= -1) (ha : 3+e₂ q≤a)
    (ht : Deep v q a t) : Eqv v (1-i*t) (e₂ q/2) := by
  have hh : e₂ q/2<0+radius q a := by linarith only [radius_ge ha,Octic.e_le q]
  rw [show 1-i*t=1-i+i*(1-t) by ring]
  exact (i_side hv hi).add_ge ((Octic.val_i v hi).ge.mul ht.minus.ge) hh

theorem turn_identity (l : Bool) (hi : i^2= -1)
    (hn : 1-turn l i≠0) (hd : 1-turn l i*t≠0) :
    i*(1+turn l i*t)/(1-turn l i*t)-eps l =
      i*(1-t)/(1+turn l i*(1-t)/(1-turn l i)) := by
  have h1 : 1+turn l i*(1-t)/(1-turn l i)=(1-turn l i*t)/(1-turn l i) := by
    field_simp;ring
  rw [h1,div_div_eq_mul_div]
  have he : i*(1+turn l i*t)-eps l*(1-turn l i*t)=i*(1-t)*(1-turn l i) := by
    cases l <;> simp [turn,eps]
    · linear_combination -hi
    · linear_combination hi
  rw [← he,sub_div,mul_div_cancel_right₀ _ hd]

theorem turned_log (j : Lift v E) (hv : Normal v q) (hi : i^2= -1)
    (ha : 3+e₂ q≤a) (ht : Deep v q a t) (hl : Log j (1-t) (-1)) :
    Eqv v (1+i*(1-t)/(1-i)) 0 ∧ Log j (1+i*(1-t)/(1-i)) 0 := by
  have h₀ := Octic.val_i v hi
  have hs := i_side hv hi
  have hq := (h₀.mul ht.minus).div hs
  have hn := radius_ge ha
  have he := Octic.e_le q
  have hh : Eqv v (1+i*(1-t)/(1-i)) 0 := (val_one v).add_ge hq.ge (by linarith)
  have li : Log j i (-e₂ q) := Octic.i_log hv j hi
  have hd : Diff j i (-1) := (li.diff h₀.ge).down (by linarith)
  have ds := ((diff_one j).down (by norm_num : (-1:ℝ)≤0)).sub hd
    (val_one v).ge h₀.ge (by norm_num)
  have ln : Log j (i*(1-t)) (-(3/2)) :=
    (li.down (by linarith)).mul (hl.down (by norm_num)) h₀.ne ht.minus.ne (by norm_num)
  have lq := ln.div ((ds.log hs).down (by linarith)) (mul_ne_zero h₀.ne ht.minus.ne)
    hs.ne (by norm_num)
  have dq : Diff j (i*(1-t)/(1-i)) 0 := (lq.diff hq.ge).down (by linarith)
  have d1 := (diff_one j).add dq (val_one v).ge (hq.ge.down (by linarith)) le_rfl
  exact ⟨hh,by simpa using d1.log hh⟩

namespace Param
variable (p : Param K A B C)

theorem turn_sides (hv : Normal v q) (ha : 3+e₂ q≤a) (ht : Deep v q a t)
    (he : p.t=turn l p.i*t) :
    Eqv v (1-p.t) (e₂ q/2) ∧ Eqv v (1+p.t) (e₂ q/2) := by
  have hh := turn_sq l p.hi
  rw [he]
  refine ⟨turned_side hv hh ha ht,?_⟩
  rw [show 1+turn l p.i*t=1-(-turn l p.i)*t by ring]
  exact turned_side hv (by rw [neg_sq];exact hh) ha ht

theorem gap (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (ha : 3+e₂ q≤ν q A) (ht : Deep v q (ν q A) t)
    (he : p.t=turn l p.i*t) (hu : u^3=p.R) :
    Eqv v (u^3-eps l) (radius q (ν q A)) ∧ Log j (u^3-eps l) (-1) := by
  have ll := log_side₁ j hv hq h.hp.1 h.hp.2.2.1 p.ha
  rw [he,mul_pow,turn_four l p.hi,one_mul] at ll
  have ls := deep_log ha ht j ll
  have hi := turn_sq l p.hi
  obtain ⟨hw,lw⟩ := turned_log j hv hi ha ht ls
  have h1 := (i_side hv hi).ne
  have h2 := (turned_side hv hi ha ht).ne
  rw [hu,R,he,turn_identity l p.hi h1 h2]
  have hv' := Octic.val_i v p.hi
  have li : Log j p.i (-1) := (Octic.i_log hv j p.hi).down (by linarith only [Octic.e_le q])
  exact ⟨by simpa using (hv'.mul ht.minus).div hw,
    (li.mul ls hv'.ne ht.minus.ne (by norm_num)).div (lw.down (by norm_num))
    (mul_ne_zero hv'.ne ht.minus.ne) hw.ne (by norm_num)⟩

end Param
end FC.Fibre.X
#print axioms FC.Fibre.X.Param.gap
