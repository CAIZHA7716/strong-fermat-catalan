import HeightSum12Orbit

/-! The finite contribution at a reciprocal pair. For prime 2 the
credit on a single mark is min(2,v₂(C))/12. This gives equality
even before imposing the power condition on C. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Infinity12
open Jet
variable {K : Type} [Field K] {v : Val K} {q B C : ℕ}
    {x y J : K} {a d b c : ℝ} {j : ℚ} {X : PairIdx 6 → K}

theorem root_order (s : Scale v a d) (hf : root J x) (hj : Eqv v J (b-c)) :
    6*|Gauss.ord v x|=max 0 (c-b-2*a) := by
  have hx : Eqv v x (Gauss.ord v x) := Gauss.finite v (root_ne hf)
  have hx6 := hx.pow 6
  rw [Nat.cast_ofNat] at hx6
  have hv := (s.four.mul hj).mul hx6
  unfold root at hf
  rw [← hf] at hv
  rcases lt_trichotomy (Gauss.ord v x) 0 with hr|hr|hr
  · have he := hv.unique ((hx6.sub (val_one v) (by linarith only [hr])).pow 2)
    rw [Nat.cast_ofNat] at he
    rw [abs_of_neg hr,max_eq_right (by linarith only [hr,he])]
    linarith only [he]
  · have hp := ((hx6.ge.down (show 0≤6*Gauss.ord v x by linarith only [hr])).sub
      (val_one v).ge).pow 2
    have he := WithTop.coe_le_coe.mp (LE.le.trans_eq hp hv)
    rw [Nat.cast_ofNat] at he
    rw [hr,abs_zero,mul_zero,max_eq_left (by linarith only [hr,he])]
  · have he := hv.unique (((val_one v).sub_right hx6.ge (by linarith only [hr])).pow 2)
    rw [Nat.cast_ofNat] at he
    rw [abs_of_pos hr,max_eq_right (by linarith only [hr,he])]
    linarith only [he]

theorem pair_order (v : Val K) (h : (x*y)^6=1) :
    Gauss.ord v x+Gauss.ord v y=0 := by
  have hx : x≠0 := by rintro rfl;norm_num at h
  have hy : y≠0 := by rintro rfl;norm_num at h
  have ha : Eqv v x (Gauss.ord v x) := Gauss.finite v hx
  have hb : Eqv v y (Gauss.ord v y) := Gauss.finite v hy
  have hv := (ha.mul hb).pow 6
  rw [h,Nat.cast_ofNat] at hv
  linarith only [hv.unique (val_one v)]

theorem j_order [CharZero K] (nv : Normal v q) (hb : 0<B) (hc : 0<C)
    (hj : |j|=(B:ℚ)/C) : Eqv v (j:K) ((B.factorization q:ℝ)-(C.factorization q:ℝ)) := by
  have hb' : Eqv v (B:K) (B.factorization q:ℝ) := nv B hb
  have hc' : Eqv v (C:K) (C.factorization q:ℝ) := nv C hc
  have hv : Eqv v ((|j|:ℚ):K) ((B.factorization q:ℝ)-(C.factorization q:ℝ)) := by
    rw [hj,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    exact hb'.div hc'
  rcases le_total 0 j with h|h
  · rwa [abs_of_nonneg h] at hv
  · rw [abs_of_nonpos h,Rat.cast_neg] at hv
    simpa only [neg_neg] using hv.neg

def bonus (q m : ℕ) : ℝ := if q=2 then min 2 (m:ℝ)/12 else 0

theorem bonus_nonneg (q m : ℕ) : 0 ≤ bonus q m := by
  unfold bonus
  split <;> positivity

theorem bonus_two {m : ℕ} (hm : 2≤m) : bonus 2 m=1/6 := by
  have hm' : (2:ℝ)≤m := by exact_mod_cast hm
  norm_num [bonus,min_eq_left hm']

theorem balance {m n : ℕ} (q : ℕ) (hcp : m≠0 → n=0) :
    max 0 ((m:ℝ)-n-2*(if q=2 then 1 else 0))+12*bonus q m=m := by
  by_cases hm : m=0
  · subst m
    have hn : (0:ℝ)≤n := by positivity
    by_cases hq : q=2 <;> simp [bonus,hq]
    linarith only [hn]
  rw [hcp hm,Nat.cast_zero,sub_zero]
  have h₀ : (0:ℝ)≤m := by positivity
  by_cases hq : q=2
  · simp only [bonus,hq,ite_true,mul_one]
    rcases le_total 2 (m:ℝ) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
      ring
  · simp [bonus,hq,h₀]

variable {z w : K}
def adj (v : Val K) (z w x : K) (q m : ℕ) := extra v z w x + bonus q m

theorem adj_ge (nv : Normal v q) (pair : Eisen z w) (x : K) (m : ℕ) :
    bonus q m ≤ adj v z w x q m := by
  exact le_add_of_nonneg_left (extra_nonneg (normal_at nv) pair _)

theorem adj_nonneg (nv : Normal v q) (pair : Eisen z w) (x : K) (m : ℕ) :
    0 ≤ adj v z w x q m := (bonus_nonneg _ _).trans (adj_ge nv pair x m)

theorem adj_two {m : ℕ} (nv : Normal v 2) (pair : Eisen z w) (x : K) (hm : 2≤m) :
    1/6 ≤ adj v z w x 2 m := (bonus_two hm) ▸ adj_ge nv pair x m

theorem adj_three {δ : ℝ} (nv : Normal v 3) (hz : z^2+z+1=0)
    (hm : 2≤δ) (hx : Eqv v (x^3-1) δ) (m : ℕ) :
    1/2 ≤ adj v z (z^2) x 3 m := by
  have s : Scale v 0 1 := by simpa [At] using normal_at nv
  exact (short_extra s hz hm hx).trans (le_add_of_nonneg_right (bonus_nonneg _ _))

end FC.Fibre.Infinity12
#print axioms FC.Fibre.Infinity12.root_order
#print axioms FC.Fibre.Infinity12.pair_order
#print axioms FC.Fibre.Infinity12.j_order
#print axioms FC.Fibre.Infinity12.balance
