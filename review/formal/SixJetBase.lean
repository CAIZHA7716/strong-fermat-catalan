import RowHeight
import ZeroChart
import ArchSix

/-! The six Eisenstein marks. Use the homogeneous row with cubic
coordinates L and R. Its finite common factor is kept in the row
minimum, so the dyadic correction will follow from the valuation of
the smaller cubic numerator. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.Six
open Jet

def m (q B : ℕ) : ℝ := B.factorization q
def e₂ (q : ℕ) : ℝ := if q=2 then 1 else 0
def e₃ (q : ℕ) : ℝ := if q=3 then 1 else 0

structure Input (a B C : ℕ) : Prop where
  hp : Primitive (a^2) B C
  he : a^2+B=C ∨ B+C=a^2

structure Root (K : Type) [Field K] (a C : ℕ) where
  z : K
  y : K
  L : K
  R : K
  hz : z^2+z+1=0
  hy : y^2=C
  hl : L^3=(a:K)+y
  hr : R^3=(a:K)-y

variable {K E : Type} [Field K] [Field E] {v : Val K}
    {a b B C q n : ℕ} {x : K} {d t : ℝ}

theorem Input.apos (h : Input a B C) : 0<a := by
  have hh := h.hp.1
  by_contra! ha
  simp [show a=0 by omega] at hh

theorem m_nonneg (q n : ℕ) : 0≤m q n := by unfold m;positivity

theorem m_pow (q b n : ℕ) : m q (b^n) = (n:ℝ)*m q b := by
  unfold m
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul]

theorem m_ge {k : ℕ} (hn : k≤n) (h : m q (b^n)≠0) : (k:ℝ)≤m q (b^n) := by
  rw [m_pow] at h ⊢
  have h1 : (1:ℝ)≤m q b := by
    have h0 : b.factorization q≠0 := by
      intro he
      apply right_ne_zero_of_mul h
      simp [m,he]
    unfold m
    exact_mod_cast (show 1≤b.factorization q by omega)
  exact le_trans (by exact_mod_cast hn : (k:ℝ)≤n) (le_mul_of_one_le_right (by positivity) h1)

theorem m_eq (h : m q B = 0) : B.factorization q=0 := by
  unfold m at h
  exact_mod_cast h

theorem m_ne (h : m q B ≠ 0) : B.factorization q≠0 := by
  intro hh
  apply h
  simp [m,hh]

theorem val_nat (hv : Normal v q) (hn : 0<n) : Eqv v (n:K) (m q n) := hv n hn
theorem v2 (hv : Normal v q) : Eqv v 2 (e₂ q) := (normal_at hv).two
theorem v3 (hv : Normal v q) : Eqv v 3 (e₃ q) := (normal_at hv).three
theorem v2n (hv : Normal v q) : Eqv v ((2:ℕ):K) (e₂ q) := by simpa using v2 hv
theorem v3n (hv : Normal v q) : Eqv v ((3:ℕ):K) (e₃ q) := by simpa using v3 hv

theorem val_nonneg (hx : Eqv v x d) (hy : Ge v x t) : t≤d :=
  WithTop.coe_le_coe.mp (le_trans hy (le_of_eq hx))

namespace Root
variable (r : Root K a C)

def U := r.L/r.R
def X := (a:K)+r.y
def Y := (a:K)-r.y
def rowX := r.R-r.L
def rowY := r.z*r.R-r.z^2*r.L

theorem product (h : Input a B C) : r.X*r.Y= (B:K) ∨ r.X*r.Y= -(B:K) := by
  have he : r.X*r.Y=(a:K)^2-C := by unfold X Y;rw [←sq_sub_sq,r.hy]
  rw [he]
  rcases h.he with h|h
  · right;rw [←h,Nat.cast_add,Nat.cast_pow];ring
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
  have h2 : Eqv v (r.y^2) (m q C) := by rw [r.hy]; exact val_nat hv h.hp.2.2.1
  simpa only [Nat.cast_ofNat] using h2.root (by decide)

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
end FC.Fibre.Six
#print axioms FC.Fibre.Six.Root.factors
#print axioms FC.Fibre.Six.Root.offset
