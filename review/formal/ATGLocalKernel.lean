import ATGLocalPeriod

/-! At each slot apply the corresponding power of Frobenius to the
column.  Pulling back the algebraic row then gives the same constant
bracket s and first coefficient D for every slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet FC.Positive
variable {A E : Type} [CommRing A] [Field E] {q k j : ℕ} {v : Val E}
    {p : Period A q v}

/-- The expansion of the lifted chart in the first-order quotient is
s + ξ D. Only the evaluation of the coefficient D is used. -/
structure Chart (p : Period A q v) where
  s : A
  hs : p.br s
  D : E

namespace Chart
variable (r : Chart p)

def Y := p.θ r.s

def row (k : ℕ) (a b : A) := p.fr k a+r.s*p.fr k b

def linear (k : ℕ) (c b : A) := p.θ c+r.D*p.θ (p.fr k b)

def vanishes (k n : ℕ) (a b : A) :=
  p.θ (r.row k a b)=0 ∧
    (n=2 → ∃ c, r.row k a b=p.ξ*c ∧ r.linear k c b=0)

def prior (M : Pattern) (k : ℕ) (a b : A) :=
  ∀ i, i<k → 0<arity M i → r.vanishes i (arity M i) a b

def layer (k j : ℕ) (a b : A) (m : ℝ) :=
  if j=0 then Eqv v (p.θ (r.row k a b)) m else
    ∃ c, r.row k a b=p.ξ*c ∧ Eqv v (r.linear k c b) m

/-- The common shift min(u,w) is restored in the numerical valuation.
The two remaining shifts are nonnegative and the column belongs to A². -/
def values (M : Pattern) (k j : ℕ) (u w : ℚ) : Set ℝ :=
  {m | ∃ a b : A, p.shift (u-min u w) ∣ a ∧ p.shift (w-min u w) ∣ b ∧
    r.prior M k a b ∧ r.layer k j a b (m-(q:ℝ)^k*(min u w:ℚ))}

theorem row_mul (k : ℕ) (u a b : A) :
    r.row k (u*a) (u*b)=p.fr k u*r.row k a b := by
  simp only [row,map_mul]
  ring

theorem linear_mul (k : ℕ) (u c b : A) :
    r.linear k (p.fr k u*c) (u*b)=p.θ (p.fr k u)*r.linear k c b := by
  simp only [linear,map_mul]
  ring

variable {r} {a b u : A} {M : Pattern} {m x : ℝ}

theorem prior.mul (h : r.prior M k a b) (u : A) : r.prior M k (u*a) (u*b) := by
  intro i hi hn
  obtain ⟨hz,hl⟩ := h i hi hn
  refine ⟨by rw [row_mul,map_mul,hz,mul_zero],?_⟩
  intro he
  obtain ⟨c,hc,ht⟩ := hl he
  exact ⟨p.fr i u*c,by rw [row_mul,hc];ring,by rw [linear_mul,ht,mul_zero]⟩

theorem layer.mul (h : r.layer k j a b m) (hu : Eqv v (p.θ (p.fr k u)) x) :
    r.layer k j (u*a) (u*b) (m+x) := by
  unfold layer at *
  split_ifs at * with hj
  · rw [row_mul,map_mul,add_comm]
    exact hu.mul h
  obtain ⟨c,hc,ht⟩ := h
  refine ⟨p.fr k u*c,by rw [row_mul,hc];ring,?_⟩
  rw [linear_mul,add_comm]
  exact hu.mul ht

theorem balanced {t : ℚ} (ht : 0≤t) (h : m∈r.values M k j (t/2) (-(t/2))) :
    ∃ a b : A, r.prior M k (p.shift t*a) b ∧
      r.layer k j (p.shift t*a) b (m+(q:ℝ)^k*(t:ℝ)/2) := by
  obtain ⟨a,b,ha,_,hh,hl⟩ := h
  have hm : min (t/2) (-(t/2))= -(t/2) := min_eq_right (by linarith)
  rw [hm,show t/2- -(t/2)=t by ring] at ha
  obtain ⟨x,rfl⟩ := ha
  refine ⟨x,b,hh,?_⟩
  rw [hm,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] at hl
  convert hl using 1
  ring

end Chart
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Chart.prior.mul
#print axioms FC.Fibre.ATG.Local.Chart.layer.mul
#print axioms FC.Fibre.ATG.Local.Chart.balanced
