import HeightSum12Val

/-! No local inequality is a hypothesis of the twelve-mark height sum.
The valuation of the denominator appears once in the entire fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.Infinity12
open Jet
variable {K : Type} [Field K] [CharZero K] {ν : Val K}
    {q A B C : ℕ} {j : ℚ} {X : PairIdx 6 → K}

theorem min_pair (a b : ℝ) (h : a+b=0) : min 0 a + min 0 b= -|a| := by
  rcases le_total 0 a with ha|ha
  · rw [min_eq_left ha,min_eq_right (by linarith only [ha,h]),abs_of_nonneg ha]
    linarith only [h]
  · rw [min_eq_right ha,min_eq_left (by linarith only [ha,h]),abs_of_nonpos ha]
    ring

theorem at_pair (hp : Primitive A B C) (hr : Ratio12 A B C j)
    (o : Orbit j X) (hq : q.Prime) (nv : Normal ν q) (z w : K) (i : Fin 6) :
    (adj ν z w (X (true,i)) q (C.factorization q)-bottom ν z w (X (true,i)))+
    (adj ν z w (X (false,i)) q (C.factorization q)-bottom ν z w (X (false,i))) =
    (C.factorization q:ℝ)/6 := by
  have hv := j_order nv hp.2.1 hp.2.2.1 hr.1
  have ha := root_order (normal_at nv) (o.eqn (false,i)) hv
  have hb := balance q (other_zero hq hp.2.2.2.2.2.1)
  have hm := min_pair _ _ (pair_order ν (o.pair i))
  unfold adj extra
  linarith only [ha,hb,hm]

theorem at_place (hp : Primitive A B C) (hr : Ratio12 A B C j)
    (o : Orbit j X) (hq : q.Prime) (nv : Normal ν q) (z w : K) :
    (∑ i, (adj ν z w (X i) q (C.factorization q)-bottom ν z w (X i))) =
      (C.factorization q:ℝ) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  simp_rw [at_pair hp hr o hq nv z w]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem aggregate_eq {I : Type} [Fintype I] (p : Places B C)
    (row adjust : I → ℕ → ℕ → ℝ) (bound : ℕ → ℝ)
    (hloc : ∀ q∈p.S, ∀ v∈p.above q, (∑ i, (adjust i q v-row i q v)) = bound q) :
    (∑ i, total p (adjust i))-(∑ i, total p (row i)) =
      ∑ q∈p.S, bound q*lg q := by
  refine le_antisymm (Infinity24.aggregate p row adjust bound
    (fun q hq a ha => (hloc q hq a ha).le)) ?_
  have hs := Infinity24.aggregate p adjust row (fun q => -bound q) (by
    intro q hq a ha
    rw [← hloc q hq a ha,← Finset.sum_neg_distrib]
    simp only [neg_sub,le_refl])
  simp_rw [neg_mul] at hs
  rw [Finset.sum_neg_distrib] at hs
  linarith only [hs]

def row (v : ℕ → ℕ → Val K) (z w : K) (X : PairIdx 6 → K)
    (i : PairIdx 6) (q a : ℕ) := bottom (v q a) z w (X i)

def adjust (v : ℕ → ℕ → Val K) (z w : K) (X : PairIdx 6 → K) (C : ℕ)
    (i : PairIdx 6) (q a : ℕ) := adj (v q a) z w (X i) q (C.factorization q)

theorem finite_sum (hp : Primitive A B C) (hr : Ratio12 A B C j) (o : Orbit j X)
    (p : Places B C) (v : ℕ → ℕ → Val K)
    (nv : ∀ q∈p.S, ∀ a∈p.above q, Normal (v q a) q) (z w : K) :
    (∑ i, total p (adjust v z w X C i))-(∑ i, total p (row v z w X i)) = lg C := by
  exact (aggregate_eq p (row v z w X) (adjust v z w X C) (fun q => (C.factorization q:ℝ))
    (fun q hq a ha => at_place hp hr o (p.prime q hq) (nv q hq a ha) z w)).trans
      (log_factor_sum p.right)

end FC.Fibre.Infinity12
#print axioms FC.Fibre.Infinity12.at_place
#print axioms FC.Fibre.Infinity12.finite_sum
