import RowHeight
import BlockOrder

/-! The finite height sum of the 24 marks. The proof is a valuation
computation at each place; no statement about the heights or the
content of the polynomial is needed as input. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Jet
open Fibre
variable {K : Type} [Field K] [CharZero K] {v : Val K} {B C q : ℕ} {t : ℤ}
    {z w J : K} {X : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K} {a b m : ℝ}

def negPart (v : Val K) (X : Fin 4 → PairIdx 3 → K) (i : Quad) :=
  -min 0 (Gauss.ord v (X i.1 i.2))

theorem split_ordinary (s : Scale v a b) (h : Split4 J X W) (hj : Eqv v J m) (hm : 0≤m) :
    ∑ i, negPart v X i=0 := by
  apply Finset.sum_eq_zero
  rintro ⟨i,t⟩ _
  have hf := h.six_fibre i t
  have hc : Eqv v (X i t) (Gauss.ord v (X i t)) := Gauss.finite v (fibre_ne hf)
  have h₀ := (finite_depth s hf hj hm (hc.pow 6)).1
  rw [Nat.cast_ofNat] at h₀
  unfold negPart
  dsimp only
  rw [min_eq_left (by linarith),neg_zero]

theorem split_negative (s : Scale v a b) (h : Split4 J X W)
    (hj : Eqv v J (-m)) (hm : 6*a<m) :
    ∑ i, negPart v X i=m-6*a := by
  obtain ⟨d,hd⟩ := h.orders (v:=v)
  have h9 : v 9=↑(2*b) := s.nine
  have hb := s.hb
  have hu : ∀ i, d i= -(m-6*a) ∨ d i=2*b+(m-6*a)/3 :=
    fun i => (Poles.profile v (h.fibre i) hj (hd i) h9 s.c64 (by linarith) hm).symm
  have ht : d 0+d 1+d 2+d 3=3*(2*b) :=
    Poles.product_value v h9 (Poles.product_of_factors h.factors) (hd 0) (hd 1) (hd 2) (hd 3)
  obtain ⟨σ,hσ⟩ := split_four hu (by linarith)
  let τ : Equiv.Perm Quad := Equiv.prodCongr σ (Equiv.refl _)
  have hterm (i : Quad) : negPart v X (τ i)=if i.1=0 then (m-6*a)/6 else 0 := by
    have hv : Eqv v ((X (σ i.1) i.2)^6) (d (σ i.1)) := by rw [h.six];exact hd _
    have hr := (hv.root (by decide)).ord
    rw [Nat.cast_ofNat,hσ] at hr
    change -min 0 (Gauss.ord v (X (σ i.1) i.2))=_
    rw [hr]
    split
    · rw [min_eq_right (by linarith)];ring
    · rw [min_eq_left (by linarith)];ring
  rw [← Equiv.sum_comp τ (negPart v X)]
  simp_rw [hterm]
  simp [Quad,PairIdx,Fintype.sum_prod_type,Fin.sum_univ_succ]
  ring

theorem finite_cost (hv : Normal v q) (hq : q.Prime) (hb : 0<B) (hc : 0<C)
    (ho : C.factorization q=0 ∨ 13≤C.factorization q)
    (ht : t.natAbs=B) (hp : B.gcd C=1)
    (h : Split4 (((t:ℚ)/C:ℚ):K) X W) (z w : K) :
    (∑ i : Quad, (extra v z w (X i.1 i.2)-bottom v z w (X i.1 i.2))) =
      (C.factorization q:ℝ) - (if q=2 then 24*Mahler.credit (C.factorization 2) else 0) := by
  have s := normal_at hv
  have hj := ratio_val hv hb hc ht
  have he (i : Quad) :
      extra v z w (X i.1 i.2)-bottom v z w (X i.1 i.2)=negPart v X i := by
    unfold extra negPart;ring
  simp_rw [he]
  rcases ho with h0|hm
  · have hu : 0≤(B.factorization q:ℝ)-(C.factorization q:ℝ) := by rw [h0];simp
    rw [split_ordinary s h hj hu]
    by_cases hq' : q=2
    · subst q;simp [Mahler.credit,h0]
    · simp [hq',h0]
  · have hz : C.factorization q≠0 := by omega
    rw [other_zero hq hp hz,Nat.cast_zero,zero_sub] at hj
    have h₁ : (13:ℝ)≤C.factorization q := by exact_mod_cast hm
    have h₂ : 6*(if q=2 then (1:ℝ) else 0)<C.factorization q := by split <;> linarith
    rw [split_negative s h hj h₂]
    by_cases hq' : q=2
    · subst q;norm_num [Mahler.credit,hz]
    · simp [hq']

end FC.Jet
#print axioms FC.Jet.finite_cost
