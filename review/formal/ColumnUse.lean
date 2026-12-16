import RowHeight
import PositiveGainRaw

/-! A finite menu of weights suffices. For each admissible chart
the local gain dominates the value of its column, including the
single charge for that flag. This accommodates the maximum of a
finite list of options; it does not require arbitrary weights to
achieve their maxima simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Jet
open Fibre Fibre.Test Gain

def line (a : Duo) (l : Bool) := if l then a.l else a.s
def direction (l : Bool) : Direction := if l then .long else .short
def wt (a b : Duo) (r : ℝ) (l : Bool) := ((line a l).wt:ℝ)+r*(line b l).wt

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}

structure Columns (j : Lift v E) (P : Profile) (q : ℕ) (z w x : K)
    (allowed : Bool → ℝ → Prop) (g : ℝ) : Prop where
  zero : ∀ y, Row z w x y → Ge v y 0 → Zero.Reading j y P q g
  pos : ∀ l y r, Flag z x l y → Ge v y 0 → 0≤r → allowed l r →
    Positive.Reading j y P q (direction l) r g

variable {z w x : K} {P : Profile} {q : ℕ} {g e r c d δ : ℝ}
    {allowed : Bool → ℝ → Prop} {l : Bool} {a b : Duo}

theorem Columns.neutral (h : Columns j P q z w x allowed g) (hp : q.Prime)
    (hs : Positive.Supported P) : CanRead j P q z w x g := by
  intro y hy hv h₀ hh hd
  exact (h.zero y hy hv).valid (by exact_mod_cast hp.two_le) hs hv hd le_rfl (by linarith)

theorem Columns.active (h : Columns j P q z w x allowed g) (hp : q.Prime)
    (hs : Positive.Supported P) (hy : Located j z x l c d)
    (hfee : allowed l (wt a b r l)) (hw : 0≤wt a b r l)
    (h₁ : c=(line a l).contact+r*(line b l).contact)
    (h₂ : d=(line a l).deriv+r*(line b l).deriv) (hc : 0≤c) (hd : d≤c)
    (he : (if l then 0 else δ)≤e) :
    duo a b P r δ .short .long l g e := by
  obtain ⟨y,hy,hy₁,hy₂⟩ := hy
  have hr := h.pos l y _ hy (hy₁.ge.down hc) hw hfee
  have hq : 2≤(q:ℝ) := by exact_mod_cast hp.two_le
  subst c;subst d
  have hh := hr.charged (a:=line a l) (b:=line b l) (t:=r)
    hq hs hy₁.ge hy₂ hc hd hw he
  cases l <;> exact hh

def menu24 (b : ℕ) (l : Bool) (u : ℝ) : Prop :=
  u=wt two24 step24 0 l ∨ u=wt regular24 step24 ((b:ℝ)-7) l ∨
  u=wt regular24 step24 ((b:ℝ)-3) l ∨ u=wt three24 step24 ((b:ℝ)-3) l

namespace View
variable [CharZero K] {B C : ℕ} {t : ℤ} (v₀ : View K E q t C)
    {G : Quad → ℝ}

def adjust (i : Quad) := extra v₀.v v₀.z v₀.w (v₀.X i.1 i.2)

theorem adjust_pos (i : Quad) : 0≤v₀.adjust i :=
  extra_nonneg (normal_at v₀.normal) v₀.pair _

def readings (B : ℕ) (G : Quad → ℝ) :=
  ∀ i : Quad, Columns v₀.j f q v₀.z v₀.w (v₀.X i.1 i.2) (menu24 (B.factorization q)) (G i)

theorem zero_readings (hq : q.Prime) (h : v₀.readings B G) : v₀.readZero G :=
  fun i => (h i).neutral hq Positive.supported_f

end View
end FC.Jet
#print axioms FC.Jet.Columns.active
#print axioms FC.Jet.View.zero_readings
