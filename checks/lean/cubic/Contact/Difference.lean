import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination

namespace SFC3.Contact
open Polynomial

abbrev Plane (A : Type*) [CommRing A] := Polynomial (Polynomial A)

variable {A k : Type*} [CommRing A] [CommRing k]

/-- Inner variable s, outer variable t. -/
noncomputable def point (f : Plane A) (s t : A) : A := (f.eval (C t)).eval s

def slope (f : Plane A) : A := (f.coeff 1).coeff 0

theorem point_origin (f : Plane A) : point f 0 0 = (f.coeff 0).coeff 0 := by
  rw [point,map_zero,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero]

theorem slope_derivative (f : Plane A) : point (derivative f) 0 0 = slope f := by
  rw [point_origin,coeff_derivative]
  simp [slope]

theorem eval_residue (π : A →+* k) {s : A} (hs : π s = 0) (p : A[X]) :
    π (p.eval s) = π (p.coeff 0) := by
  rw [coeff_zero_eq_eval_zero,← eval₂_at_apply,← eval₂_at_apply,hs,map_zero]

theorem point_residue (π : A →+* k) {s t : A} (hs : π s = 0) (ht : π t = 0)
    (f : Plane A) : π (point f s t) = π (point f 0 0) := by
  let φ := π.comp (evalRingHom s)
  have hz : φ (C t) = 0 := by simp [φ,ht]
  rw [point_origin]
  exact (eval_residue φ hz f).trans (eval_residue π hs (f.coeff 0))

variable {V : A[X]} {f q : Plane A}

def Difference (f : Plane A) (V : A[X]) (q : Plane A) : Prop :=
  f - C (f.eval V) = (X - C V)*q

theorem difference_exists (f : Plane A) (V : A[X]) : ∃ q, Difference f V q :=
  X_sub_C_dvd_sub_C_eval

theorem Difference.eval_at (h : Difference f V q) (W : A[X]) :
    f.eval W - f.eval V = (W - V)*q.eval W := by
  simpa only [eval_sub,eval_C,eval_mul,eval_X] using congrArg (eval W) h

theorem Difference.at_point (h : Difference f V q) (s t : A) :
    point f s t - (f.eval V).eval s = (t - V.eval s)*point q s t := by
  simpa only [point,eval_sub,eval_C,eval_mul] using congrArg (eval s) (h.eval_at (C t))

theorem Difference.at_graph (h : Difference f V q) :
    q.eval V = (derivative f).eval V := by
  have he := congrArg (fun p => (derivative p).eval V) h
  simpa [derivative_mul] using he.symm

theorem graph_origin (hV : V.coeff 0 = 0) (f : Plane A) :
    (f.eval V).coeff 0 = point f 0 0 := by
  have hz : evalRingHom 0 V = 0 := by
    change V.eval 0 = 0
    rwa [← coeff_zero_eq_eval_zero]
  rw [point_origin,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero (f.coeff 0)]
  exact eval_residue (evalRingHom 0) hz f

theorem Difference.origin (h : Difference f V q) (hV : V.coeff 0 = 0) :
    point q 0 0 = slope f := by
  rw [← graph_origin hV,h.at_graph,graph_origin hV,slope_derivative]

end SFC3.Contact
