import OcticJetGlobal
import XJetChoiceBase

/-! The octic directions are Euclidean. There are two plain affine
charts and finitely many charged choices with prescribed weights.
A charged chart is requested only at the actual contact threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Octic
open Jet Gain Spectral

abbrev Index (K : Type) := K ⊕ Bool × K

variable {K : Type} [Field K] {v : Val K} {B z q : ℕ} {a : Index K}

def chart : Index K → K
  | .inl y => y
  | .inr (_,y) => y

def neutral : Index K → Prop
  | .inl _ => True
  | .inr _ => False

def dir (l : Bool) : Test.Direction := if l then .slope else .axis

def charge (B q : ℕ) (l : Bool) : ℝ :=
  if l then first.l.wt+(m q B-7)*step.l.wt else first.s.wt+(m q B-7)*step.s.wt

def weight (B q : ℕ) : Index K → ℝ
  | .inl _ => 0
  | .inr (l,_) => charge B q l

def fee : Index K → ℝ
  | .inl _ => 0
  | .inr (l,_) => Test.cost (dir l)

namespace Root
variable (r : Root K B z)

def Legal (v : Val K) (q : ℕ) (support : Prop) : Index K → Prop
  | .inl y => r.AxisRow y ∧ Ge v y 0
  | .inr (l,y) => support ∧ 7≤m q B ∧
    (if l then r.SlopeRow y else r.AxisRow y) ∧ Ge v y (m q B/2)

theorem ratio_finite (A B : K) : {y | A≠0 ∧ y*A=B}.Finite := by
  apply Set.Subsingleton.finite
  intro y hy t ht
  exact mul_right_cancel₀ hy.1 (hy.2.trans ht.2.symm)

theorem finite (v : Val K) (q : ℕ) (support : Prop) :
    {a | r.Legal v q support a}.Finite := by
  have h₁ : {y | r.AxisRow y}.Finite := (ratio_finite r.X r.Y).union (ratio_finite r.Y r.X)
  have h₂ : {y | r.SlopeRow y}.Finite := by
    apply ((ratio_finite r.X (r.X-r.Y)).union (ratio_finite r.X (r.X+r.Y))).subset
    rintro y ⟨hx,h|h⟩
    · exact .inl ⟨hx,h⟩
    · exact .inr ⟨hx,h⟩
  let plain (y : K) : Index K := .inl y
  let pay (l : Bool) (y : K) : Index K := .inr (l,y)
  apply ((h₁.image plain).union ((h₁.image (pay false)).union (h₂.image (pay true)))).subset
  rintro (y|⟨l,y⟩) h
  · exact .inl ⟨y,h.1,rfl⟩
  cases l
  · exact .inr (.inl ⟨y,h.2.2.1,rfl⟩)
  · exact .inr (.inr ⟨y,h.2.2.1,rfl⟩)

theorem row_ne [CharZero K] : r.X≠0 ∨ r.Y≠0 := by
  by_cases hx : r.X=0
  · right
    have hu : r.U=1 := (sub_eq_zero.mp hx).symm
    have hi : r.i≠0 := by
      intro e
      have hh := r.hi
      rw [e] at hh
      norm_num at hh
    rw [Y,hu,one_add_one_eq_two]
    exact mul_ne_zero hi (by norm_num)
  exact .inl hx

theorem nonempty [CharZero K] (v : Val K) (q : ℕ) (support : Prop) :
    {a | r.Legal v q support a}.Nonempty := by
  obtain ⟨y,hy,h₀⟩ := Choice.ordinary v r.X r.Y
  refine ⟨.inl y,?_,h₀⟩
  rcases hy with h|h
  · left
    refine ⟨?_,h⟩
    intro e
    rw [e,mul_zero] at h
    exact (r.row_ne.resolve_left (not_not.mpr e)) h.symm
  · right
    refine ⟨?_,h⟩
    intro e
    rw [e,mul_zero] at h
    exact (r.row_ne.resolve_right (not_not.mpr e)) h.symm

variable {r} {support : Prop}

theorem Legal.integral (ha : r.Legal v q support a) :
    Ge v (chart a) 0 ∧ 0≤weight B q a ∧ (¬support → weight B q a=0) := by
  rcases a with y|⟨l,y⟩
  · exact ⟨ha.2,le_rfl,fun _ => rfl⟩
  obtain ⟨hp,hm,_,hy⟩ := ha
  refine ⟨hy.down (by linarith),?_,fun h => (h hp).elim⟩
  cases l <;> norm_num [weight,charge,first,step] <;> linarith only [hm]

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.finite
#print axioms FC.Fibre.Octic.Root.nonempty
#print axioms FC.Fibre.Octic.Root.Legal.integral
