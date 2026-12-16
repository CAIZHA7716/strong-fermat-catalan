import SixJetLocal
import ShortD

/-! The dihedral region uses the two largest terms with B=A+C.
A positive order in B or C is either three at two or at least five.
The unmeasured A also permits order one at two. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.D
open Jet Six Cubic Factors FC.Uniform

structure Input (A B C : ℕ) : Prop where
  hp : Primitive A B C
  he : B=A+C
  aa : ∀ q, m q A=0 ∨ (q=2 ∧ m q A=1) ∨ 3≤m q A
  bc : ∀ q, Uniform.Admissible (B.factorization q) q ∧ Uniform.Admissible (C.factorization q) q

structure Root (K : Type) [Field K] (B C : ℕ) where
  z : K
  b : K
  c : K
  L : K
  R : K
  hz : z^2+z+1=0
  hb : b^2=B
  hc : c^2=C
  hl : L^3=c+b
  hr : R^3=c-b

variable {K E : Type} [Field K] [Field E] {v : Val K}
  {A B C q n z g d e u w : ℕ} {x : K} {k t : ℝ} {l : Bool}

theorem input (h : Pair 5 (z^3) g d e u w)
    (ho : Hyp 5 g ((3-g)*z^3) d e) (he : max d e=(3-g)*z^3+min d e) :
    Input ((3-g)*z^3) (max d e) (min d e) := by
  refine ⟨(ordered h.prim).1,he,?_,pair_admissible h⟩
  intro q
  obtain ⟨a,ha⟩ := (ho.1 q).1
  unfold m
  rw [ha]
  split
  · next hq =>
    rcases Nat.eq_zero_or_pos a with h|h
    · exact .inr (.inl ⟨hq.2,by simp [h]⟩)
    · exact .inr (.inr (by exact_mod_cast (show 3≤1+3*a by omega)))
  · rcases Nat.eq_zero_or_pos a with h|h
    · exact .inl (by simp [h])
    · exact .inr (.inr (by exact_mod_cast (show 3≤0+3*a by omega)))

theorem other (hq : q.Prime) (h : B.gcd C=1) (hb : m q B≠0) : m q C=0 := by
  by_contra hc
  exact hq.not_dvd_one (h ▸ Nat.dvd_gcd (m_dvd hb) (m_dvd hc))

def side (B C : ℕ) (l : Bool) := if l then C else B

theorem Input.measured (h : Input A B C) (q : ℕ) (l : Bool) :
    Uniform.Admissible ((side B C l).factorization q) q := by
  cases l
  · exact (h.bc q).1
  · exact (h.bc q).2

theorem Input.measured_pos (h : Input A B C) (l : Bool) : 0<side B C l := by
  cases l
  · exact h.hp.2.1
  · exact h.hp.2.2.1

theorem age (hp : Uniform.Admissible (n.factorization q) q) (hn : m q n≠0) :
    3≤m q n ∧ ((q=2 ∧ m q n=3) ∨ 5≤m q n) := by
  rcases hp with e|⟨e,h⟩|h
  · exact (m_ne hn e).elim
  · subst q;norm_num [m,h]
  · have he : 5≤m q n := by unfold m;exact_mod_cast h
    exact ⟨by linarith,.inr he⟩

theorem square_order (hv : Normal v q) (hn : 0<n) (hx : x^2=(n:K)) :
    Eqv v x (m q n/2) := by
  have h : Eqv v (x^2) (m q n) := by rw [hx];exact val_nat hv hn
  simpa only [Nat.cast_ofNat] using h.root (by decide)

namespace Root
variable (r : Root K B C)

def X := r.c+r.b
def Y := r.c-r.b
def U := r.L/r.R
def rowX := r.R-r.L
def rowY := r.z*r.R-r.z^2*r.L
def chosen (l : Bool) := if l then r.c else r.b

theorem sq (l : Bool) : (r.chosen l)^2=(side B C l:K) := by
  cases l
  · exact r.hb
  · exact r.hc

theorem product (h : Input A B C) : r.X*r.Y= -(A:K) := by
  unfold X Y
  rw [←sq_sub_sq,r.hb,r.hc,h.he,Nat.cast_add]
  ring

theorem val_prod (h : Input A B C) (hv : Normal v q) :
    Eqv v (r.X*r.Y) (m q A) := by rw [r.product h];exact (val_nat hv h.hp.1).neg

theorem cube_eq : r.U^3=r.X/r.Y := by rw [U,div_pow,r.hl,r.hr];rfl

theorem offset (l : Bool) (hn : r.Y≠0) : r.U^3-eps l=2*r.chosen l/r.Y := by
  rw [r.cube_eq,div_sub' hn]
  cases l <;> simp [X,Y,eps,chosen] <;> ring

theorem bval (h : Input A B C) (hv : Normal v q) : Eqv v r.b (m q B/2) :=
  square_order hv h.hp.2.1 r.hb

theorem cval (h : Input A B C) (hv : Normal v q) : Eqv v r.c (m q C/2) :=
  square_order hv h.hp.2.2.1 r.hc

theorem factors (h : Input A B C) (hv : Normal v q) :
    ∃ s t, Eqv v r.X s ∧ Eqv v r.Y t ∧ 0≤s ∧ 0≤t ∧ s+t=m q A := by
  have hp := r.val_prod h hv
  obtain ⟨s,hs⟩ := finite v (left_ne_zero_of_mul hp.ne)
  obtain ⟨t,ht⟩ := finite v (right_ne_zero_of_mul hp.ne)
  have hb := (r.bval h hv).ge.down (div_nonneg (m_nonneg q B) (by norm_num : (0:ℝ)≤2))
  have hc := (r.cval h hv).ge.down (div_nonneg (m_nonneg q C) (by norm_num : (0:ℝ)≤2))
  exact ⟨s,t,hs,ht,val_nonneg hs (hc.add hb),val_nonneg ht (hc.sub hb),(hs.mul ht).unique hp⟩

theorem sides (hx : Eqv v r.X k) (hy : Eqv v r.Y t) :
    Eqv v r.L (k/3) ∧ Eqv v r.R (t/3) := by
  change Eqv v (r.c+r.b) k at hx
  change Eqv v (r.c-r.b) t at hy
  rw [←r.hl] at hx
  rw [←r.hr] at hy
  exact ⟨by simpa only [Nat.cast_ofNat] using hx.root (by decide),
         by simpa only [Nat.cast_ofNat] using hy.root (by decide)⟩

theorem Uval (hx : Eqv v r.X k) (hy : Eqv v r.Y t) : Eqv v r.U ((k-t)/3) := by
  obtain ⟨hl,hr⟩ := r.sides hx hy
  rw [sub_div]
  exact hl.div hr

end Root
end FC.Fibre.D
#print axioms FC.Fibre.D.input
#print axioms FC.Fibre.D.Root.offset
