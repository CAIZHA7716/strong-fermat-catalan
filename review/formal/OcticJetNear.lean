import OcticJetZero

/-! Positive depth from a product of two integral factors. The
cofactor is a unit with integral jet, so it can be discarded. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Octic
open Jet

variable {K : Type} [Field K] {v : Val K} {x z B q : ℕ} {a b : K} {c : ℝ}

def Near (v : Val K) (s : K) (c : ℝ) := Eqv v s c ∧
  ∀ {E : Type} [Field E] (j : Lift v E), Log j s (-1)

def Regular (v : Val K) (s : K) := Cert v s 0 0

theorem Regular.one (v : Val K) : Regular v 1 := ⟨(val_one v).ge,fun j => diff_one j⟩
theorem Regular.add (h : Regular v a) (k : Regular v b) : Regular v (a+b) :=
  ⟨h.1.add k.1,fun j => (h.2 j).add (k.2 j) h.1 k.1 le_rfl⟩
theorem Regular.sub (h : Regular v a) (k : Regular v b) : Regular v (a-b) :=
  ⟨h.1.sub k.1,fun j => (h.2 j).sub (k.2 j) h.1 k.1 le_rfl⟩
theorem Regular.mul (h : Regular v a) (k : Regular v b) : Regular v (a*b) :=
  ⟨by simpa using h.1.mul k.1,fun j => (h.2 j).mul (k.2 j) h.1 k.1 le_rfl⟩
theorem Regular.sq (h : Regular v a) : Regular v (a^2) := by rw [pow_two];exact h.mul h

theorem Regular.near (h : Regular v a) (ha : Eqv v a 0) : Near v a 0 :=
  ⟨ha,fun j => ((h.2 j).log ha).down (by norm_num)⟩

theorem Near.mul (h : Near v a c) (k : Near v b 0) : Near v (a*b) c :=
  ⟨by simpa using h.1.mul k.1,fun j => (h.2 j).mul (k.2 j) h.1.ne k.1.ne (by norm_num)⟩

theorem Near.div (h : Near v a c) (k : Near v b 0) : Near v (a/b) c :=
  ⟨by simpa using h.1.div k.1,fun j => (h.2 j).div (k.2 j) h.1.ne k.1.ne (by norm_num)⟩

theorem Near.cancel (h : Near v (a*b) c) (k : Near v a 0) : Near v b c := by
  have hh := h.div k
  rwa [mul_div_cancel_left₀ _ k.1.ne] at hh

theorem Near.cert (h : Near v a c) : Cert v a c (c-1) :=
  ⟨h.1.ge,fun j => ((h.2 j).diff h.1.ge).down (by linarith)⟩

theorem separate (ha : Regular v a) (hb : Regular v b) (hs : Eqv v (a+b) 0)
    (hp : Near v (a*b) c) :
    (Near v a c ∧ Near v b 0) ∨ (Near v a 0 ∧ Near v b c) := by
  by_cases hu : Eqv v a 0
  · have h := ha.near hu
    exact Or.inr ⟨h,hp.cancel h⟩
  · have hl : v (a+b)<v a := lt_of_eq_of_lt hs (lt_of_le_of_ne ha.1 (Ne.symm hu))
    have he : Eqv v b 0 := by simpa [Eqv] using (v.map_sub_eq_of_lt_left hl).trans hs
    have h := hb.near he
    rw [mul_comm] at hp
    exact Or.inl ⟨hp.cancel h,h⟩

theorem unit_fst (ha : Ge v a 0) (hb : Ge v b 0) (hp : Eqv v (a*b) 0) :
    Eqv v a 0 := by
  have hl : v a≤v (a*b) := by rw [v.map_mul];exact le_add_of_nonneg_right hb
  exact le_antisymm (hl.trans (Eq.le hp)) ha

namespace Root
variable (r : Root K B z)

theorem axis_of_near (hu : Regular v r.U) (hi : Near v r.i 0) (h2 : Near v 2 0)
    (hh : Near v (1-r.U^2) c) : r.Axis v c (c-1) := by
  have he : Eqv v (1-r.U+(1+r.U)) 0 := by rw [show 1-r.U+(1+r.U)=2 by ring];exact h2.1
  rw [show 1-r.U^2=(1-r.U)*(1+r.U) by ring] at hh
  rcases separate ((Regular.one v).sub hu) ((Regular.one v).add hu) he hh with h|h
  · have hy : Near v r.Y 0 := hi.mul h.2
    exact ⟨r.X/r.Y,Or.inr ⟨hy.1.ne,div_mul_cancel₀ _ hy.1.ne⟩,(h.1.div hy).cert⟩
  · have hy : Near v r.Y c := by unfold Y;rw [mul_comm];exact h.2.mul hi
    exact ⟨r.Y/r.X,Or.inl ⟨h.1.1.ne,div_mul_cancel₀ _ h.1.1.ne⟩,(hy.div h.1).cert⟩

theorem slope_of_near (hu : Regular v r.U) (hi : Regular v r.i) (h2 : Near v 2 0)
    (hx : Near v (1-r.U^2) 0) (hh : Near v (1+r.U^2) c) : r.Slope v c (c-1) := by
  have ha : Regular v r.X := (Regular.one v).sub hu
  have hb : Regular v r.Y := hi.mul ((Regular.one v).add hu)
  rw [show 1-r.U^2=(1-r.U)*(1+r.U) by ring] at hx
  have hX : Near v r.X 0 := ha.near (unit_fst ha.1 ((Regular.one v).add hu).1 hx.1)
  have hs : Eqv v (r.X-r.Y+(r.X+r.Y)) 0 := by
    rw [show r.X-r.Y+(r.X+r.Y)=r.X*2 by ring];exact (hX.mul h2).1
  have e : (r.X-r.Y)*(r.X+r.Y)=(1+r.U^2)*2 := by
    unfold X Y
    linear_combination -(1+r.U)^2*r.hi
  have hp : Near v ((r.X-r.Y)*(r.X+r.Y)) c := by rw [e];exact hh.mul h2
  rcases separate (ha.sub hb) (ha.add hb) hs hp with h|h
  · exact ⟨(r.X-r.Y)/r.X,hX.1.ne,Or.inl (div_mul_cancel₀ _ hX.1.ne),(h.1.div hX).cert⟩
  · exact ⟨(r.X+r.Y)/r.X,hX.1.ne,Or.inr (div_mul_cancel₀ _ hX.1.ne),(h.2.div hX).cert⟩

variable [CharZero K]

theorem classify (h : Input x z B) (hv : Place v q) (hq : q.Prime) (hb : 7≤m q B) :
    (Eqv v (1-r.U^2) (m q B/2) ∧ Eqv v (1+r.U^2) 0 ∧ r.Axis v (m q B/2) (m q B/2-1)) ∨
    (Eqv v (1-r.U^2) 0 ∧ Eqv v (1+r.U^2) (m q B/2) ∧ r.Slope v (m q B/2) (m q B/2-1)) := by
  have he : e q=0 := by
    have hh : q≠2 := by intro e';subst q;linarith only [hb,h.oddB]
    exact ite_eq_right hh
  have hc : m q (z^4)=0 := by
    by_contra hc
    linarith only [hb,(h.units hq hc).1]
  have hi : Regular v r.i := by
    refine ⟨(val_i v r.hi).ge,?_⟩
    intro E _ j
    simpa [he] using (i_log hv j r.hi).diff (val_i v r.hi).ge
  have h2 : Near v 2 0 := by
    have h₂ := hv.two
    rw [he] at h₂
    exact ⟨h₂,fun j => ((diff_two j).log h₂).down (by norm_num)⟩
  have hn : Near v (-1) 0 := ⟨(val_one v).neg,fun j => (log_neg j).down (by norm_num)⟩
  have hu := r.vu_unit h hv hq hc
  have hU : Regular v r.U := by
    refine ⟨hu.ge,?_⟩
    intro E _ j
    simpa [he] using r.du_unit h hv hq j hc (Or.inr (by linarith only [hb]))
  have ht : Near v r.t (m q B/2) := by
    refine ⟨by simpa [hc] using r.vt h hv,?_⟩
    intro E _ j
    simpa [he] using r.lt_bound h hv hq j
  have hu' := hU.sq.near (by simpa using hu.pow 2)
  have hh : Near v ((1-r.U^2)*(1+r.U^2)) (m q B/2) := by
    rw [show (1-r.U^2)*(1+r.U^2)=r.t*r.U^2*2*(-1) by linear_combination -r.t_eq h.hz]
    exact ((ht.mul hu').mul h2).mul hn
  have hs : Eqv v (1-r.U^2+(1+r.U^2)) 0 := by
    rw [show 1-r.U^2+(1+r.U^2)=2 by ring]
    exact h2.1
  rcases separate ((Regular.one v).sub hU.sq) ((Regular.one v).add hU.sq) hs hh with a|a
  · exact Or.inl ⟨a.1.1,a.2.1,r.axis_of_near hU (hi.near (val_i v r.hi)) h2 a.1⟩
  · exact Or.inr ⟨a.1.1,a.2.1,r.slope_of_near hU hi h2 a.1 a.2⟩

theorem pair (h : Input x z B) (hv : Place v q) (hq : q.Prime) (hb : 7≤m q B) :
    let c := m q B/2
    (r.Axis v c (c-1) ∧ r.rot.Slope v c (c-1)) ∨
    (r.Slope v c (c-1) ∧ r.rot.Axis v c (c-1)) := by
  have hh := r.rot.classify h hv hq hb
  have he : r.rot.U^2= -(r.U^2) := by dsimp only [rot];rw [mul_pow,r.hi,neg_one_mul]
  rw [he,sub_neg_eq_add,←sub_eq_add_neg] at hh
  rcases r.classify h hv hq hb with a|a <;> rcases hh with b|b
  · linarith only [hb,a.1.unique b.2.1]
  · exact Or.inl ⟨a.2.2,b.2.2⟩
  · exact Or.inr ⟨a.2.2,b.2.2⟩
  · linarith only [hb,a.1.unique b.2.1]

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.pair
#print axioms FC.Fibre.Octic.Root.axis_of_near
#print axioms FC.Fibre.Octic.Root.slope_of_near
