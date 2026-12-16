import Dual24Polynomial
import FiniteHeight24

/-! Gauss bounds for a split polynomial at an additive valuation.
Synthetic division descends through the coefficients when the root is
integral and ascends when the reciprocal is integral. No choice of a
generic residue point is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Thirteen.Dual
open Polynomial Jet Fibre
variable {K : Type} [Field K] {v : Val K} {P Q : K[X]}
    {a m : ℝ} {x b : K}

def Bounds (v : Val K) (P : K[X]) (a : ℝ) : Prop := ∀ i, Ge v (P.coeff i) a

theorem Bounds.add (hp : Bounds v P a) (hq : Bounds v Q a) :
    Bounds v (P+Q) a := by
  intro i
  rw [coeff_add]
  exact (hp i).add (hq i)

theorem single_bound (h : Ge v x a) (n : ℕ) : Bounds v (C x*X^n) a := by
  intro i
  rw [coeff_C_mul_X_pow]
  split
  · exact h
  · exact Ge.zero _ _

private theorem low (P : K[X]) (x : K) :
    ((X-C x)*P).coeff 0= -(x*P.coeff 0) := by
  rw [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub]

private theorem step (P : K[X]) (x : K) (n : ℕ) :
    ((X-C x)*P).coeff (n+1)=P.coeff n-x*P.coeff (n+1) := by
  rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul]

theorem remove_root (hx : Eqv v x m) :
    Bounds v ((X-C x)*P) a ↔ Bounds v P (a-min 0 m) := by
  constructor
  · intro h
    rcases le_total 0 m with hm|hm
    · rw [min_eq_left hm,sub_zero]
      suffices hs : ∀ k n : ℕ, P.natDegree<n+k → Ge v (P.coeff n) a from
        fun n => hs (P.natDegree+1) n (by omega)
      intro k
      induction k with
      | zero =>
        intro n hn
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        exact Ge.zero _ _
      | succ k ih =>
        intro n hn
        have he := h (n+1)
        rw [step] at he
        have ht := he.add ((hx.ge.mul (ih (n+1) (by omega))).down (by linarith))
        rwa [sub_add_cancel] at ht
    · rw [min_eq_right hm]
      intro n
      induction n with
      | zero =>
        apply Ge.cancel _ hx
        have ht := (h 0).neg
        rwa [low,neg_neg] at ht
      | succ n ih =>
        apply Ge.cancel _ hx
        have he := h (n+1)
        rw [step] at he
        have ht := (ih.down (show a≤a-m by linarith)).sub he
        rwa [sub_sub_cancel] at ht
  · intro h
    have hh (n : ℕ) : Ge v (x*P.coeff n) a :=
      (hx.ge.mul (h n)).down (by linarith only [min_le_right (0:ℝ) m])
    intro n
    cases n with
    | zero => rw [low];exact (hh 0).neg
    | succ n =>
      rw [step]
      exact ((h n).down (by linarith only [min_le_left (0:ℝ) m])).sub (hh _)

theorem all_roots {I : Type} (U : I → K) (hu : ∀ i,U i≠0) (hb : Eqv v b m)
    (s : Finset I) (a : ℝ) :
    Bounds v (C b*∏ i∈s,(X-C (U i))) a ↔ a≤m+∑i∈s,min 0 (Gauss.ord v (U i)) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    rw [Finset.prod_empty,mul_one,Finset.sum_empty,add_zero]
    constructor
    · intro h
      have hh := h 0
      rw [coeff_C,ite_eq_left rfl] at hh
      exact hh.bound hb
    · intro ha n
      rw [coeff_C]
      split
      · exact hb.ge.down ha
      · exact Ge.zero _ _
  | @insert i s hi ih =>
    have hx : Eqv v (U i) (Gauss.ord v (U i)) := Gauss.finite v (hu i)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,mul_left_comm,remove_root hx,ih]
    constructor <;> intro h <;> linarith

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.all_roots
