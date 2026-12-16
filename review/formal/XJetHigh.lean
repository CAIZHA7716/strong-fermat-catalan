import XJetTurn

/-! The two active quarters have the indicated depth, jet and
content at the same mark. The opposite half only needs a zero-
weight chart in either orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
noncomputable section
namespace FC.Fibre.X
open Jet

variable {K E : Type} [Field K] [Field E] {v : Val K}
  {n A B C q : ℕ} {i t u ζ : K} {a : ℝ} {l : Bool}

def depth (q : ℕ) (a : ℝ) (l : Bool) :=
  if q=3 then a-3/2+(if l then 1 else 0) else radius q a

def offLoss (q : ℕ) := e₂ q + e₃ q/2

theorem off_pos (q : ℕ) : 0≤offLoss q := by
  unfold offLoss e₂ Octic.e e₃
  split_ifs <;> norm_num

theorem active_row (hv : Normal v q) (hz : ζ^2+ζ+1=0)
    (hm : 2≤a) (hx : Eqv v (u^3-eps l) a) :
    Ge v (1-u) (feeAt (e₃ q) l) ∧ Ge v (ζ-ζ^2*u) (feeAt (e₃ q) l) := by
  have hs : Scale v (e₂ q) (e₃ q) := normal_at hv
  have hh : e₃ q=0 ∨ (e₃ q=1 ∧ e₂ q=0) := by
    unfold e₂ Octic.e e₃;split_ifs <;> simp_all
  obtain ⟨ω,hw,hp,_⟩ := choose_root hs hz (by linarith only [hm,hs.sum,hs.ha]) hx
  have ht := target_min hs hz hh hw
  have ha : Ge v (1-ω) (feeAt (e₃ q) l) := ht.ge.trans (min_le_left _ _)
  have hb : Ge v (ζ-ζ^2*ω) (feeAt (e₃ q) l) := ht.ge.trans (min_le_right _ _)
  have hd : Ge v (u-ω) (feeAt (e₃ q) l) := hp.ge.down
    (by unfold feeAt;split <;> linarith only [hm,hs.sum,hs.ha])
  have hy : Ge v (ζ^2*(u-ω)) (feeAt (e₃ q) l) := by
    simpa using (cube_unit v (eisen hz).right).ge.mul hd
  constructor
  · rw [show 1-u=1-ω-(u-ω) by ring];exact ha.sub hd
  · rw [show ζ-ζ^2*u=ζ-ζ^2*ω-ζ^2*(u-ω) by ring];exact hb.sub hy

namespace Param
variable [CharZero K] (p : Param K A B C)

theorem active (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (ha : 3+e₂ q≤ν q A) (ht : Deep v q (ν q A) t)
    (he : p.t=turn l p.i*t) (hu : u^3=p.R) (hz : ζ^2+ζ+1=0) :
    ∃ s, Flag ζ u l s ∧ Eqv v s (depth q (ν q A) l) ∧
      Diff j s (depth q (ν q A) l-1) := by
  obtain ⟨hv',hl⟩ := p.gap h hv hq j ha ht he hu
  by_cases h3 : q=3
  · subst q
    simpa [depth,radius,e₂,Octic.e] using flag_three j hv hz (radius_ge ha) hv' hl
  · simpa [depth,h3] using flag_other j hv h3 hz (by linarith only [radius_ge ha]) hv' hl

omit [CharZero K] in
theorem deep_sides (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (ha : 3+e₂ q≤ν q A) (ht : Deep v q (ν q A) t)
    (he : p.t=t ∨ p.t= -t) :
    Log j (1-t) (-1) ∧ Log j (1+t) (-1) := by
  have hl := log_side₁ j hv hq h.hp.1 h.hp.2.2.1 p.ha
  have h4 : p.t^4=t^4 := by rcases he with h|h <;> rw [h];ring
  rw [h4] at hl
  have hm := deep_log ha ht j hl
  have hd : Reg j (1-t) 0 :=
    hm.reg ht.minus (by linarith only [radius_ge ha]) (by linarith only [radius_ge ha])
  have dt : Reg j t 0 := by simpa using (reg_one j le_rfl).sub hd le_rfl
  have hu := ((reg_one j le_rfl).add dt le_rfl).log ht.plus
  exact ⟨hm,hu.down (by linarith only [Octic.e_le q])⟩

omit [CharZero K] in
theorem off_log (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (ha : 3+e₂ q≤ν q A) (ht : Deep v q (ν q A) t)
    (he : p.t=t ∨ p.t= -t) (hu : u^3=p.R) :
    Log j u (-1-e₃ q) ∧
      (Eqv v u ((radius q (ν q A)-e₂ q)/3) ∨
       Eqv v u⁻¹ ((radius q (ν q A)-e₂ q)/3)) := by
  obtain ⟨lm,lp⟩ := p.deep_sides h hv hq j ha ht he
  have li : Log j p.i (-1) := (Octic.i_log hv j p.hi).down (by linarith only [Octic.e_le q])
  have hi := Octic.val_i v p.hi
  have h1 : Log j (u^3) (-1) := by
    rw [hu,R]
    rcases he with he|he
    · rw [he]
      exact (li.mul lp hi.ne ht.plus.ne (by norm_num)).div lm
        (mul_ne_zero hi.ne ht.plus.ne) ht.minus.ne (by norm_num)
    · rw [he,sub_neg_eq_add,←sub_eq_add_neg]
      exact (li.mul lm hi.ne ht.minus.ne (by norm_num)).div lp
        (mul_ne_zero hi.ne ht.minus.ne) ht.plus.ne (by norm_num)
  have hv' : Eqv v u ((radius q (ν q A)-e₂ q)/3) ∨
      Eqv v u⁻¹ ((radius q (ν q A)-e₂ q)/3) := by
    rcases he with he|he
    · right
      have he' : Eqv v (u^3) (0+e₂ q-radius q (ν q A)) := by
        rw [hu,R,he];exact (hi.mul ht.plus).div ht.minus
      exact ((he'.root (by decide)).inv).shift (by push_cast;ring)
    · left
      have he' : Eqv v (u^3) (0+radius q (ν q A)-e₂ q) := by
        rw [hu,R,he,sub_neg_eq_add,←sub_eq_add_neg];exact (hi.mul ht.minus).div ht.plus
      simpa using he'.root (by decide)
  have hn : u≠0 := by
    rcases hv' with h|h
    · exact h.ne
    · intro e;apply h.ne;rw [e,inv_zero]
  exact ⟨h1.root hn (e₃v hv) (by norm_num),hv'⟩

theorem off (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E)
    (ha : 3+e₂ q≤ν q A) (ht : Deep v q (ν q A) t)
    (he : p.t=t ∨ p.t= -t) (hu : u^3=p.R) (hz : ζ^2+ζ+1=0) :
    InChart j ζ (ζ^2) u (offLoss q) := by
  obtain ⟨hl,hv'⟩ := p.off_log h hv hq j ha ht he hu
  have hp : 0<(radius q (ν q A)-e₂ q)/3 := by linarith only [radius_ge ha,Octic.e_le q]
  have h₁ : (if q=3 then (1:ℝ) else 0)/2≤offLoss q := by
    unfold offLoss e₃;linarith only [Octic.e_nonneg q]
  have h₂ : -offLoss q ≤ (if q=3 then (1:ℝ) else 0)/2 +
      ((radius q (ν q A)-e₂ q)/3+(-1-e₃ q)) := by
    unfold offLoss e₃ radius;linarith only [ha,Octic.e_nonneg q]
  have hs := normal_at hv
  have hr := rational_law j hv hq
  rcases hv' with h|h
  · exact chart_pos hs hr (eisen hz) h hp hl h₁ h₂
  · have hn : u≠0 := by intro e;apply h.ne;rw [e,inv_zero]
    have li := hl.inv hn (by unfold e₃;split <;> norm_num)
    exact (chart_pos hs hr (eisen hz).flip h hp li h₁ h₂).reverse hn

end Param
end FC.Fibre.X
#print axioms FC.Fibre.X.Param.active
#print axioms FC.Fibre.X.Param.off
#print axioms FC.Fibre.X.active_row
