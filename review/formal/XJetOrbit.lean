import XJetHigh

/-! The twelve points are labeled by a fourth-root choice and a
cube-root choice. At each active place one signed quarter turn moves
the selected fourth root to the first position. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.X
open Jet Gain

abbrev Index := Bool × PairIdx 3

def phase {K : Type} [Field K] (a b : Bool) (i : K) : K :=
  if a then turn b i else eps b

def shift (a b : Bool) (k : Index) : Index :=
  (Bool.xor a k.1, Bool.xor (Bool.xor b k.2.1) (a && k.1),k.2.2)

def unshift (a b : Bool) (k : Index) : Index :=
  (Bool.xor a k.1,Bool.xor (Bool.xor b k.2.1) (a && (Bool.xor a k.1)),k.2.2)

def perm (a b : Bool) : Equiv.Perm Index where
  toFun := shift a b
  invFun := unshift a b
  left_inv := by
    rintro ⟨c,d,k⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  right_inv := by
    rintro ⟨c,d,k⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

variable {K E : Type} [Field K] [Field E] {v : Val K}
  {n A B C q : ℕ} {i t : K} {a b : Bool}

theorem phase_four (a b : Bool) (hi : i^2= -1) : (phase a b i)^4=1 := by
  cases a
  · cases b <;> norm_num [phase,eps]
  · exact turn_four b hi

theorem phase_shift (a b : Bool) (k : Index) (hi : i^2= -1) :
    phase (perm a b k).1 (perm a b k).2.1 i =
      phase k.1 k.2.1 i * phase a b i := by
  rcases k with ⟨c,d,k⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [phase,perm,shift,eps,turn,←pow_two,hi]

def Param.branch (p : Param K A B C) (a b : Bool) : Param K A B C where
  i := p.i
  t := phase a b p.i*p.t
  hi := p.hi
  ht := by rw [mul_pow,phase_four a b p.hi,one_mul];exact p.ht
  ha := by rw [mul_pow,phase_four a b p.hi,one_mul];exact p.ha

structure Marked (K : Type) [Field K] (A B C : ℕ) where
  p : Param K A B C
  ζ : K
  hz : ζ^2+ζ+1=0
  U : K
  μ : K
  hu : U^3=p.R
  hm : μ^3=1-p.t

structure Orbit (K : Type) [Field K] (A B C : ℕ) where
  p : Param K A B C
  ζ : K
  hz : ζ^2+ζ+1=0
  u : Bool → Bool → K
  μ : Bool → Bool → K
  hu : ∀ a b, (u a b)^3=(p.branch a b).R
  hm : ∀ a b, (μ a b)^3=1-(p.branch a b).t

namespace Orbit
variable (r : Orbit K A B C)

def point (k : Index) : Marked K A B C where
  p := r.p.branch k.1 k.2.1
  ζ := r.ζ
  hz := r.hz
  U := r.u k.1 k.2.1 * r.ζ^(k.2.2.val)
  μ := r.μ k.1 k.2.1
  hu := by
    rw [mul_pow,pow_right_comm r.ζ,(eisen r.hz).left,one_pow,mul_one,r.hu]
  hm := r.hm k.1 k.2.1

theorem select (h : Input n A B C) (hv : Normal v q) (hq : q.Prime) (ha : 3+e₂ q≤ν q A) :
    ∃ (σ : Equiv.Perm Index) (t : K), Deep v q (ν q A) t ∧
      ∀ k, (r.point (σ k)).p.t = phase k.1 k.2.1 (r.point (σ k)).p.i*t := by
  have hh : ∃ a b, Deep v q (ν q A) (phase a b r.p.i*r.p.t) := by
    rcases r.p.select h hv hq ha with (h|h)|(h|h)
    · exact ⟨false,false,by simpa [phase,eps] using h⟩
    · exact ⟨false,true,by simpa [phase,eps] using h⟩
    · exact ⟨true,true,h⟩
    · exact ⟨true,false,by simpa [phase,turn] using h⟩
  obtain ⟨a,b,hd⟩ := hh
  refine ⟨perm a b,_,hd,?_⟩
  intro k
  dsimp only [point,Param.branch]
  rw [phase_shift a b k r.p.hi,mul_assoc]

end Orbit

namespace Marked
variable (r : Marked K A B C)

def lam := r.μ*r.U
def fst := r.μ-r.lam
def snd := r.ζ*r.μ-r.ζ^2*r.lam
def content (v : Val K) := min (v r.fst) (v r.snd)

theorem xy : r.fst=r.μ*(1-r.U) ∧ r.snd=r.μ*(r.ζ-r.ζ^2*r.U) := by
  unfold fst snd lam
  constructor <;> ring

variable [CharZero K]

theorem cube (h : Input n A B C) : r.lam^3=r.p.i*(1+r.p.t) := by
  rw [lam,mul_pow,r.hm,r.hu,Param.R,mul_div_cancel₀ _ (r.p.sides h).1]

theorem lower (h : Input n A B C) {a : ℝ}
    (h₁ : Ge v (1-r.p.t) a) (h₂ : Ge v (1+r.p.t) a) :
    ↑(a/3) ≤ r.content v := by
  have hm : Ge v r.μ (a/3) := by
    have hn : r.μ≠0 := by intro e;apply (r.p.sides h).1;rw [←r.hm,e];norm_num
    obtain ⟨s,hs⟩ := Jet.finite v hn
    rw [←r.hm] at h₁
    have hh := h₁.bound (hs.pow 3)
    push_cast at hh
    exact hs.ge.down (by linarith)
  have hl : Ge v r.lam (a/3) := by
    have h3 : Ge v (r.lam^3) a := by
      rw [r.cube h];simpa using (Octic.val_i v r.p.hi).ge.mul h₂
    have hn : r.lam≠0 := by
      have hh : r.lam^3≠0 := by
        rw [r.cube h];exact mul_ne_zero (Octic.val_i v r.p.hi).ne (r.p.sides h).2
      intro e;rw [e] at hh;norm_num at hh
    obtain ⟨s,hs⟩ := Jet.finite v hn
    have hh := h3.bound (hs.pow 3)
    push_cast at hh
    exact hs.ge.down (by linarith)
  have ez := eisen r.hz
  exact le_min (hm.sub hl)
    (((cube_unit v ez.left).ge.mul hm).sub ((cube_unit v ez.right).ge.mul hl) |>.down
      (by linarith))

end Marked
end FC.Fibre.X
#print axioms FC.Fibre.X.Orbit.select
#print axioms FC.Fibre.X.Marked.lower
