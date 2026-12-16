import SixJetLocal
import ThirteenMarks

/-! Signed cubic rows for the six-point cover in exponent 13.
The sign of C is determined by the primitive equation. In particular,
the field equation for y does not require a choice of real square root. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.Six13
open Jet
open Six (m e₂ e₃ m_nonneg m_pow m_ge m_eq m_ne val_nat v2 v3 v2n v3n val_nonneg m_dvd e2bounds e3bounds deep_chart)

structure Input (a B C : ℕ) : Prop where
  hp : Primitive (a^2) B C

structure Root (K : Type) [Field K] (a B C : ℕ) where
  z : K
  y : K
  L : K
  R : K
  hz : z^2+z+1=0
  hy : y^2=if a^2+C=B then -(C:K) else (C:K)
  hl : L^3=(a:K)+y
  hr : R^3=(a:K)-y

variable {K E : Type} [Field K] [Field E] {v : Val K}
    {a b B C q n : ℕ} {x : K} {d t : ℝ}

theorem Input.apos (h : Input a B C) : 0<a := by
  have hh := h.hp.1
  by_contra! ha
  simp [show a=0 by omega] at hh

namespace Root
variable (r : Root K a B C)

def U := r.L/r.R
def X := (a:K)+r.y
def Y := (a:K)-r.y
def rowX := r.R-r.L
def rowY := r.z*r.R-r.z^2*r.L

theorem product (h : Input a B C) : r.X*r.Y= (B:K) ∨ r.X*r.Y= -(B:K) := by
  unfold X Y
  rw [←sq_sub_sq,r.hy]
  by_cases he : a^2+C=B
  · left
    rw [ite_eq_left he,←he,Nat.cast_add,Nat.cast_pow];ring
  rw [ite_eq_right he]
  rcases h.hp.2.2.2.2.2.2 with h|h|h
  · right;rw [←h,Nat.cast_add,Nat.cast_pow];ring
  · contradiction
  · left;rw [←Nat.cast_pow,←h,Nat.cast_add];ring

theorem val_prod (h : Input a B C) (hv : Normal v q) :
    Eqv v (r.X*r.Y) (m q B) := by
  have hb := val_nat hv h.hp.2.1
  rcases r.product h with h|h
  · rw [h];exact hb
  · rw [h];exact hb.neg

theorem log_prod (h : Input a B C) (hv : Normal v q) (hq : q.Prime) (j : Lift v E) :
    Log j (r.X*r.Y) (-1) := by
  have hb := Gauss.Jets.nlog j hv hq B h.hp.2.1
  rcases r.product h with he|he
  · rw [he];exact hb
  · rw [he,←neg_one_mul]
    exact ((Gauss.Jets.log_neg1 j).down (by norm_num)).mul hb (neg_ne_zero.mpr one_ne_zero)
      (val_nat hv h.hp.2.1).ne (by norm_num)

theorem yval (h : Input a B C) (hv : Normal v q) : Eqv v r.y (m q C/2) := by
  have h2 : Eqv v (r.y^2) (m q C) := by
    have hf := val_nat hv h.hp.2.2.1
    rw [r.hy]
    split
    · exact hf.neg
    · exact hf
  simpa only [Nat.cast_ofNat] using h2.root (by decide)

theorem ylog (h : Input a B C) (hv : Normal v q) (j : Lift v E)
    (ht : t≤0) (hl : Log j (C:K) t) : Log j (r.y^2) t := by
  rw [r.hy]
  split
  · rw [←neg_one_mul]
    exact ((Gauss.Jets.log_neg1 j).down ht).mul hl (neg_ne_zero.mpr one_ne_zero)
      (val_nat hv h.hp.2.2.1).ne ht
  · exact hl

theorem yge (h : Input a B C) (hv : Normal v q) : Ge v r.y 0 :=
  (r.yval h hv).ge.down (div_nonneg (m_nonneg q C) (by norm_num))

theorem xge (h : Input a B C) (hv : Normal v q) : Ge v r.X 0 :=
  ((val_nat hv h.apos).ge.down (m_nonneg _ _)).add (r.yge h hv)

theorem ysub (h : Input a B C) (hv : Normal v q) : Ge v r.Y 0 :=
  ((val_nat hv h.apos).ge.down (m_nonneg _ _)).sub (r.yge h hv)

theorem factors (h : Input a B C) (hv : Normal v q) :
    ∃ u w, Eqv v r.X u ∧ Eqv v r.Y w ∧ 0≤u ∧ 0≤w ∧ u+w=m q B := by
  have hp := r.val_prod h hv
  obtain ⟨u,hu⟩ := finite v (left_ne_zero_of_mul hp.ne)
  obtain ⟨w,hw⟩ := finite v (right_ne_zero_of_mul hp.ne)
  exact ⟨u,w,hu,hw,val_nonneg hu (r.xge h hv),val_nonneg hw (r.ysub h hv),
    (hu.mul hw).unique hp⟩

theorem sides (hx : Eqv v r.X d) (hy : Eqv v r.Y t) :
    Eqv v r.L (d/3) ∧ Eqv v r.R (t/3) := by
  change Eqv v ((a:K)+r.y) d at hx
  change Eqv v ((a:K)-r.y) t at hy
  rw [←r.hl] at hx
  rw [←r.hr] at hy
  exact ⟨by simpa only [Nat.cast_ofNat] using hx.root (by decide),
         by simpa only [Nat.cast_ofNat] using hy.root (by decide)⟩

theorem Uval (hx : Eqv v r.X d) (hy : Eqv v r.Y t) : Eqv v r.U ((d-t)/3) := by
  obtain ⟨hl,hr⟩ := r.sides hx hy
  rw [sub_div]
  exact hl.div hr

theorem cube_eq : r.U^3=r.X/r.Y := by rw [U,div_pow,r.hl,r.hr];rfl

theorem offset (hn : r.Y≠0) : r.U^3-1=2*r.y/r.Y := by
  rw [r.cube_eq,div_sub_one hn]
  unfold X Y
  ring

end Root
end FC.Fibre.Six13
#print axioms FC.Fibre.Six13.Root.factors
#print axioms FC.Fibre.Six13.Root.offset
