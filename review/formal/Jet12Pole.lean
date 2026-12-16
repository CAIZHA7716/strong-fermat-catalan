import Jet12Base

/-! Positive order of the denominator. Use either x or x⁻¹ according
to the local valuation. The same calculation applies in all residue
characteristics, and the even dyadic denominator uses rootCost = 1. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12

def loss (q c : ℕ) : ℝ := if q=2 then Local12.h₂ c
  else if q=3 then Local12.h₃ c else if c=0 then 0 else max 0 (1-(c:ℝ)/6)
def ordC (q c : ℕ) : ℝ := ((c:ℝ)-2*(if q=2 then 1 else 0))/6

theorem loss_nonneg (q c : ℕ) : 0≤loss q c := by
  unfold loss Local12.h₂ Local12.h₃
  split_ifs <;> first | norm_num1;positivity | positivity

theorem pole_loss (q c : ℕ) (hc : 4≤c) :
    (if q=3 then (1:ℝ) else 0)/2≤loss q c ∧
    -loss q c≤(if q=3 then (1:ℝ) else 0)/2+
      (ordC q c+(-rootCost q c-(if q=3 then 1 else 0))) := by
  have hn : c≠0 := by omega
  by_cases h₂ : q=2
  · subst q
    by_cases he : c%2=0 <;>
      simp only [loss,Local12.h₂,ordC,rootCost,he,hn,ite_true,ite_false,
        show (2:ℕ)≠3 by decide,ne_eq,not_true_eq_false,not_false_eq_true,
        and_true,and_false] <;>
      constructor <;> first | exact (by norm_num : (0:ℝ)/2≤0).trans (le_max_left _ _) |
        rw [← neg_le_neg_iff,neg_neg];apply le_max_of_le_right;linarith
  by_cases h₃ : q=3
  · subst q
    simp only [loss,Local12.h₃,ordC,rootCost,h₂,hn,ite_true,ite_false,false_and]
    refine ⟨le_max_left _ _,?_⟩
    linarith only [le_max_right (1/2:ℝ) (3/2-(c:ℝ)/6)]
  simp only [loss,ordC,rootCost,h₂,h₃,hn,ite_false,false_and]
  constructor <;> linarith only [le_max_left (0:ℝ) (1-c/6),le_max_right (0:ℝ) (1-c/6)]

variable {K E : Type} [Field K] [Field E] [CharZero K] {v : Val K}
    {x z w : K} {q B C : ℕ} {u : ℚ}

theorem input_pole (j : Lift v E) (nv : Normal v q) (hq : q.Prime)
    (pair : Eisen z w) (hb : 0<B) (hc : 0<C) (hr : |u|=(B:ℚ)/C)
    (hB : B.factorization q=0) (hC : 4≤C.factorization q)
    (hf : root (u:K) x) (hx : Eqv v x (ordC q (C.factorization q))) :
    InChart j z w x (loss q (C.factorization q)) := by
  have s := normal_at nv
  have hp : 0<ordC q (C.factorization q) := by
    have h : 4≤(C.factorization q:ℝ) := by exact_mod_cast hC
    unfold ordC;split <;> linarith
  have hl := rational_square j nv hq hb hc hr (Or.inl hB)
    (by rw [hB,zero_add] : B.factorization q+C.factorization q=C.factorization q) (rad_sq hf)
  have ht := hx.pow 3
  rw [Nat.cast_ofNat] at ht
  have hT := rad_pole s ht (by linarith) (rootCost_bounds _ _).1 hl
  obtain ⟨hh,hh'⟩ := pole_loss q _ hC
  exact chart_pos s (rational_law j nv hq) pair hx hp
    (hT.root hx.ne (n:=3) (by simpa using s.three)
      (by linarith only [(rootCost_bounds q (C.factorization q)).1])) hh hh'

theorem pole (j : Lift v E) (nv : Normal v q) (hq : q.Prime)
    (pair : Eisen z w) (hb : 0<B) (hc : 0<C) (hr : |u|=(B:ℚ)/C)
    (hB : B.factorization q=0) (hC : 4≤C.factorization q)
    (hf : root (u:K) x) : InChart j z w x (loss q (C.factorization q)) := by
  have h := root_order (normal_at nv) hf (j_order nv hb hc hr)
  have hh : 4≤(C.factorization q:ℝ) := by exact_mod_cast hC
  rw [hB,Nat.cast_zero,sub_zero,max_eq_right (by split <;> linarith)] at h
  have hx : Eqv v x (Gauss.ord v x) := Gauss.finite _ (root_ne hf)
  rcases le_total 0 (Gauss.ord v x) with h'|h'
  · rw [abs_of_nonneg h'] at h
    exact input_pole j nv hq pair hb hc hr hB hC hf (hx.shift (by unfold ordC;linarith))
  rw [abs_of_nonpos h'] at h
  have hi := root_inv hf (y:=x⁻¹) (by rw [mul_inv_cancel₀ hx.ne,one_pow])
  exact InChart.reverse (input_pole j nv hq pair.flip hb hc hr hB hC hi
    (hx.inv.shift (by unfold ordC;linarith))) hx.ne

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.pole
