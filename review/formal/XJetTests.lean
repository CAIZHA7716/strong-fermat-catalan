import XJetOffer

/-! The local readings use the actual affine coordinate and its first
coefficient. The weight at a place is prescribed only after selecting
the relevant fourth-root branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.X
open Jet Gain Cubic Local24

def startRow (q : ℕ) (l : Bool) := if l then (initial q).l else (initial q).s
def stepRow (l : Bool) := if l then step24.l else step24.s
def dir (l : Bool) : Test.Direction := if l then .long else .short
def weight (q : ℕ) (a : ℝ) (l : Bool) := (startRow q l).wt+(a-3)*(stepRow l).wt

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
  {n A B C q : ℕ} {t s : K} {a d g : ℝ} {l : Bool}

theorem rows (ha : 3+e₂ q≤a) (l : Bool) :
    ((startRow q l).contact:ℝ)+(a-3)*(stepRow l).contact=depth q a l ∧
    ((startRow q l).deriv:ℝ)+(a-3)*(stepRow l).deriv=depth q a l-1 ∧
    0≤depth q a l ∧ 0≤weight q a l := by
  cases l <;> by_cases h2 : q=2 <;> by_cases h3 : q=3 <;>
    norm_num [startRow,stepRow,weight,initial,dyad,step24,regular24,three24,
      h2,h3,depth,radius,e₂,Octic.e] at ha ⊢ <;>
    (first | omega | (repeat' apply And.intro) <;> linarith)

theorem paid (hq : q.Prime) (ha : 3+e₂ q≤a)
    (hr : Positive.Reading j s f q (dir l) (weight q a l) g)
    (hc : Eqv v s (depth q a l)) (hd : Diff j s (depth q a l-1))
    (he : activeCredit q l≤d) : e₂ q/6+pay q a l ≤ g+d := by
  obtain ⟨e1,e2,hc0,hw⟩ := rows ha l
  have hb : Test.charged f (startRow q l) (stepRow l) (dir l) (a-3) (activeCredit q l) g d := by
    apply hr.charged (by exact_mod_cast hq.two_le) Positive.supported_f _ _ _ _ hw he
    · rw [e1];exact hc.ge
    · rw [e2];exact hd
    · rw [e1];exact hc0
    · rw [e1,e2];linarith
  have hh := Test.charged_bound hb
  cases l <;> simpa [startRow,stepRow,dir,activeCredit,feeAt,Test.factor,pay,Duo.read,
    splitPay,add_assoc] using hh

namespace Marked
variable (r : Marked K A B C)

def Neutral (j : Lift v E) (q : ℕ) (g : ℝ) := ∀ s, Jet.Row r.ζ (r.ζ^2) r.U s →
  Ge v s 0 → Zero.Reading j s f q g

def Active (j : Lift v E) (q : ℕ) (l : Bool) (g : ℝ) := ∀ s, Flag r.ζ r.U l s →
  Ge v s (depth q (ν q A) l) → Positive.Reading j s f q (dir l) (weight q (ν q A) l) g

def Sample (v : Val K) (q : ℕ) (g : ℝ) :=
  ∃ (E : Type) (_ : Field E) (j : Lift v E),
    ((ν q A=0 ∨ ν q A=1) → r.Neutral j q g) ∧
    (3+e₂ q≤ν q A → ∀ t, Deep v q (ν q A) t →
      ((r.p.t=t ∨ r.p.t= -t) → r.Neutral j q g) ∧
      (∀ l, r.p.t=turn l r.p.i*t → r.Active j q l g))

theorem zero {u : ℝ} (hq : q.Prime) (hr : r.Neutral j q g)
    (h : InChart j r.ζ (r.ζ^2) r.U u) (hu : 0≤u) :
    Zero.Valid f q 0 (-u) g := by
  obtain ⟨s,hs,hc,hd⟩ := h
  exact (hr s hs hc).valid (by exact_mod_cast hq.two_le) Positive.supported_f hc hd le_rfl
    (neg_nonpos.mpr hu)

end Marked
end FC.Fibre.X
#print axioms FC.Fibre.X.paid
