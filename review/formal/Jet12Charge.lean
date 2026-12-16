import Jet12Active
import Tests46

/-! A test row may intentionally use a weaker contact estimate.
It is checked against the true contact and derivative before using
the spectral column. The one extra zero-weight flag is for order 5
at the dyadic place. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12 Gain Test
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w x : K} {q m : ℕ} {l : Bool} {e g r δ : ℝ} {a b : Duo}
    {P : Profile} {M : Bool → ℝ → Prop}

structure Data (j : Lift v E) (P : Profile) (q m : ℕ) (z w x : K)
    (M : Bool → ℝ → Prop) (g : ℝ) : Prop where
  cols : Columns j P q z w x M g
  joint : (q=2 ∧ m=5) → ∀ l y, Flag z x l y → Ge v y 0 → Zero.Reading j y P q g

def C (a b : Duo) (r : ℝ) (l : Bool) := ((line a l).contact:ℝ)+r*(line b l).contact
def D (a b : Duo) (r : ℝ) (l : Bool) := ((line a l).deriv:ℝ)+r*(line b l).deriv

def Fits (q m : ℕ) (l : Bool) (a b : Duo) (r : ℝ) :=
  0≤wt a b r l ∧ 0≤C a b r l ∧ D a b r l≤C a b r l ∧
  C a b r l≤depth q m l ∧ D a b r l≤depth q m l-rootCost q m

theorem Data.charge (h : Data j P q m z w x M g)
    (hq : q.Prime) (hs : Positive.Supported P) (hx : Hit j z x l q m e)
    (hm : M l (wt a b r l)) (hf : Fits q m l a b r)
    (hδ : δ=(if q=3 then 1/2 else 0)) : duo a b P r δ .short .long l g e := by
  obtain ⟨hw,hc,hd,h₁,h₂⟩ := hf
  obtain ⟨⟨y,hy,hv,ht⟩,he⟩ := hx
  have hh := h.cols.pos l y _ hy (hv.ge.down (hc.trans h₁)) hw hm
  subst δ
  have hr := hh.charged (a:=line a l) (b:=line b l) (t:=r)
    (by exact_mod_cast hq.two_le) hs (hv.ge.down h₁) (ht.down h₂) hc hd hw he
  cases l <;> exact hr

theorem Data.at_five (h : Data j d4 2 5 z w x M g) (hx : Hit j z x l 2 5 e) :
    0≤e ∧ Zero.Valid d4 2 (5/2) (1/2) g := by
  obtain ⟨⟨y,hy,hv,ht⟩,he⟩ := hx
  norm_num [depth,rootCost,credit] at hv ht he
  have h₀ := h.joint ⟨rfl,rfl⟩ l y hy (hv.ge.down (by norm_num))
  rw [Nat.cast_ofNat] at h₀
  exact ⟨he,h₀.valid le_rfl Positive.supported_d4 hv.ge ht (by norm_num) (by norm_num)⟩

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.Data.charge
#print axioms FC.Fibre.Project12.Data.at_five
