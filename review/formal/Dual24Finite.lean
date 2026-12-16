import Dual24Content
import HeightSum12Finite

/-! Exact finite contribution on the dual fibre. Both corrections
are included in the local gain before averaging over places. The total
is the logarithm of the absolute value of the signed numerator. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Thirteen.Dual
open Jet Fibre Polynomial
variable {K I : Type} [Field K] [Fintype I] {v : Val K}
    {q B N : ℕ} {t : ℤ} {U : I → K}

theorem minimum_sum (hv : Normal v q) (hq : q.Prime) (hb : 0<B) (hn : 0<N)
    (ht : t.natAbs=B) (hp : B.gcd N=1)
    (ho : B.factorization q=0 ∨ 3≤B.factorization q)
    (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber (t:K) (N:K) (U i)) :
    (B.factorization q:ℝ) + ∑ i, min 0 (Gauss.ord v (U i)) =
      content q (B.factorization q) := by
  have ht' := signed_val hv (t:=t) (by omega)
  rw [ht] at ht'
  have he (r : ℝ) : Bounds v (poly (t:K) (N:K)) r ↔
      r ≤ (B.factorization q:ℝ) + ∑ i, min 0 (Gauss.ord v (U i)) := by
    rw [poly_factor ht'.ne hcard hU hf]
    exact all_roots U (fun i => (hf i).nonzero ht'.ne) ht'.neg Finset.univ r
  exact le_antisymm (content_upper hv hq hb hn ht hp ho ((he _).mpr le_rfl))
    ((he _).mp (content_lower hv hb ht ho N))

theorem at_place (hv : Normal v q) (hq : q.Prime) (hb : 0<B) (hn : 0<N)
    (ht : t.natAbs=B) (hp : B.gcd N=1)
    (ho : B.factorization q=0 ∨ 3≤B.factorization q)
    (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber (t:K) (N:K) (U i)) (z w : K) :
    (∑ i, (extra v z w (U i) + credit q (B.factorization q)-bottom v z w (U i))) =
      (B.factorization q:ℝ) := by
  have h := minimum_sum hv hq hb hn ht hp ho hcard hU hf
  have he (i : I) : extra v z w (U i) + credit q (B.factorization q)-bottom v z w (U i) =
      credit q (B.factorization q) - min 0 (Gauss.ord v (U i)) := by unfold extra;ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,
    Nat.cast_ofNat,credit_eq]
  linarith only [h]

def row (v : ℕ → ℕ → Val K) (z w : K) (U : I → K) (i : I) (q l : ℕ) :=
  bottom (v q l) z w (U i)

def adjust (v : ℕ → ℕ → Val K) (z w : K) (U : I → K) (B : ℕ) (i : I) (q l : ℕ) :=
  extra (v q l) z w (U i) + credit q (B.factorization q)

theorem finite_sum (hb : 0<B) (hn : 0<N) (ht : t.natAbs=B) (hp : B.gcd N=1)
    (ho : ∀ q,B.factorization q=0 ∨ 3≤B.factorization q)
    (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber (t:K) (N:K) (U i))
    (p : Places B N) (v : ℕ → ℕ → Val K)
    (nv : ∀ q : ℕ, q.Prime → ∀ l∈p.above q, Normal (v q l) q) (z w : K) :
    (∑ i, total p (adjust v z w U B i))-(∑ i, total p (row v z w U i)) = lg B :=
  (Infinity12.aggregate_eq p (row v z w U) (adjust v z w U B)
    (fun q => (B.factorization q:ℝ))
    (fun q hq l hl => at_place (nv q (p.prime q hq) l hl) (p.prime q hq)
      hb hn ht hp (ho q) hcard hU hf z w)).trans (log_factor_sum p.left)

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.minimum_sum
#print axioms FC.Thirteen.Dual.finite_sum
