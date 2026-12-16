import Super
import Fibre

/-! Per-mark, per-place integrals. One row may be increased by any
nonnegative real multiple of a second row. A two-column table is read
before averaging so the short and long flags can have different weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre
open Gain

structure Row where
  contact : ℚ
  deriv : ℚ
  wt : ℚ

def Row.ok (r : Row) : Prop :=
  r.deriv≤r.contact ∧ 0≤r.wt ∧ (r.wt=0 → 0≤r.deriv)
def Row.step (r : Row) : Prop := r.deriv≤r.contact ∧ 0<r.wt

def Row.read (a b : Row) (P : Profile) (flag : ℚ) (t : ℝ) :=
  paid P (a.contact+t*b.contact) (a.deriv+t*b.deriv) (a.wt+t*b.wt) flag
def Row.term (a : Row) (P : Profile) (flag : ℚ) :=
  charge P a.contact a.deriv a.wt flag

theorem Row.bound {a b : Row} {P : Profile} {flag : ℚ} {t : ℝ}
    (ha : a.ok) (hb : b.step) (hp : Admissible P) (hm : 0≤mass P)
    (hf : 0<flag) (ht : 0≤t) :
    value (a.term P flag) + t*value (b.term P flag) ≤ a.read b P flag t :=
  line_integral hp hm ha.1 ha.2.1 ha.2.2 hb.1 hb.2 hf ht

structure Duo where
  s : Row
  l : Row

abbrev Pay := Bool → ℝ
def splitPay (s l : ℝ) : Pay := fun j => if j then l else s
def flat (x : ℝ) : Pay := fun _ => x
def blend (p : Pay) : ℝ := (p false + p true)/2

def Duo.read (a b : Duo) (P : Profile) (t : ℝ) (δ : ℝ := 0)
    (f₀ : ℚ := 3/4) (f₁ : ℚ := 1/12) : Pay :=
  splitPay (δ + a.s.read b.s P f₀ t) (a.l.read b.l P f₁ t)
def Duo.rate (a : Duo) (P : Profile) (δ : ℝ := 0)
    (f₀ : ℚ := 3/4) (f₁ : ℚ := 1/12) :=
  (δ + value (a.s.term P f₀) + value (a.l.term P f₁))/2

theorem Duo.bound {a b : Duo} {P : Profile} {t : ℝ} {f₀ f₁ : ℚ}
    (h₀ : a.s.ok) (h₁ : a.l.ok) (k₀ : b.s.step) (k₁ : b.l.step)
    (hp : Admissible P) (hm : 0≤mass P) (hf : 0<f₀) (hg : 0<f₁)
    (ht : 0≤t) (δ : ℝ) :
    a.rate P δ f₀ f₁ + t*b.rate P 0 f₀ f₁ ≤ blend (a.read b P t δ f₀ f₁) := by
  simp only [rate,blend,read,splitPay,ite_true,Bool.false_eq_true,ite_false]
  linarith only [Row.bound h₀ k₀ hp hm hf ht,Row.bound h₁ k₁ hp hm hg ht]

@[simp] theorem blend_flat (x : ℝ) : blend (flat x)=x := by unfold blend flat; ring

abbrev PairIdx (k : ℕ) := Bool × Fin k
abbrev Quad := Fin 4 × PairIdx 3

def pairPay (k : ℕ) (p : Pay) (i : PairIdx k) := p i.1
def quadPay (a b : Pay) (i : Quad) :=
  if i.1=0 then a i.2.1 else b i.2.1

theorem sum_pair (k : ℕ) (p : Pay) :
    (∑ i, pairPay k p i) = (Fintype.card (PairIdx k) : ℝ)*blend p := by
  simp [pairPay,Fintype.sum_prod_type,blend,PairIdx]
  ring

theorem sum_quad (a b : Pay) :
    (∑ i, quadPay a b i) = (Fintype.card Quad : ℝ)*((blend a+3*blend b)/4) := by
  simp [quadPay,Fintype.sum_prod_type,blend,Quad,PairIdx,Fin.sum_univ_succ]
  ring

instance (a : Row) : Decidable a.ok := by unfold Row.ok; infer_instance
instance (a : Row) : Decidable a.step := by unfold Row.step; infer_instance

theorem Duo.regular {a b : Duo} {P : Profile} {t : ℝ}
    (h₀ : a.s.ok) (h₁ : a.l.ok) (k₀ : b.s.step) (k₁ : b.l.step)
    (hp : Admissible P) (hm : 0≤mass P) (ht : 0≤t) :
    avg (short P a.s.contact a.s.deriv a.s.wt) (long P a.l.contact a.l.deriv a.l.wt) +
    t*avg (short P b.s.contact b.s.deriv b.s.wt) (long P b.l.contact b.l.deriv b.l.wt) ≤
    blend (a.read b P t) := by
  simpa only [rate,zero_add,avg,short,long,Row.term]
    using bound h₀ h₁ k₀ k₁ hp hm (by norm_num : (0:ℚ)<3/4) (by norm_num : (0:ℚ)<1/12) ht 0

theorem Duo.ramified {a b : Duo} {P : Profile} {t : ℝ}
    (h₀ : a.s.ok) (h₁ : a.l.ok) (k₀ : b.s.step) (k₁ : b.l.step)
    (hp : Admissible P) (hm : 0≤mass P) (ht : 0≤t) :
    at3 (short P a.s.contact a.s.deriv a.s.wt) (long P a.l.contact a.l.deriv a.l.wt) +
    t*avg (short P b.s.contact b.s.deriv b.s.wt) (long P b.l.contact b.l.deriv b.l.wt) ≤
    blend (a.read b P t (1/2)) := by
  simpa only [rate,zero_add,at3,avg,short,long,Row.term]
    using bound h₀ h₁ k₀ k₁ hp hm (by norm_num : (0:ℚ)<3/4) (by norm_num : (0:ℚ)<1/12) ht (1/2)

end FC.Fibre
#print axioms FC.Fibre.Duo.bound
#print axioms FC.Fibre.sum_quad
