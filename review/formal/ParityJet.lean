import HeightSum12Full
import GoodUse

/-! An even order at 2 removes the one-unit loss from extracting
a square root. Only the parity of the two orders enters. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Jet
open Fibre

def rootCost (q m : ℕ) : ℝ := if q=2 ∧ m%2≠0 then 2 else 1

theorem rootCost_bounds (q m : ℕ) : 1≤rootCost q m ∧ rootCost q m≤2 := by
  unfold rootCost;split <;> norm_num

variable {K E : Type} [Field K] [Field E] {v : Val K}
    {q B C n m : ℕ} {t : K} {u : ℚ}

theorem even_log (j : Lift v E) (hv : Normal v 2) (hn : 0<n)
    (hm : n.factorization 2%2=0) : Log j (n:K) 0 := by
  let d := n.factorization 2/2
  have he : d*2=n.factorization 2 := by unfold d;omega
  have hd : (2^d)^2∣n := by rw [← pow_mul,he];exact Nat.ordProj_dvd n 2
  obtain ⟨a,ha⟩ := hd
  have hc : (n:K)=((2:K)^d)^2*(a:K) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (Nat.cast (R:=K)) ha
  have h₂ := (show Scale v 1 0 from normal_at hv).two
  have hy := ((h₂.pow d).pow 2).shift (show ((2:ℕ):ℝ)*(d*1)=(n.factorization 2:ℝ) by
    rw [← he,Nat.cast_mul];ring)
  have hx : Eqv v (a:K) 0 := by
    have h₀ : Eqv v (n:K) (n.factorization 2:ℝ) := hv n hn
    have h := h₀.div hy
    rw [hc,mul_div_cancel_left₀ _ hy.ne,sub_self] at h
    exact h
  have hl := ((diff_two j).log h₂).repeat_pow h₂.ne (by norm_num) d
  have hl' := hl.pow (pow_ne_zero d h₂.ne)
    (show Eqv v ((2:ℕ):K) 1 by simpa using h₂) (by norm_num)
  rw [hc]
  exact (hl'.down (by norm_num)).mul (((diff_nat j a).1.log hx).down (by norm_num))
    hy.ne hx.ne le_rfl

variable [CharZero K]

theorem even_ratio (j : Lift v E) (hv : Normal v 2) (hb : 0<B) (hc : 0<C)
    (hb' : B.factorization 2%2=0) (hc' : C.factorization 2%2=0)
    (hu : |u|=(B:ℚ)/C) : Log j (u:K) 0 := by
  have h : Log j ((|u|:ℚ):K) 0 := by
    rw [hu,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    exact (even_log j hv hb hb').div (even_log j hv hc hc')
      (by exact_mod_cast hb.ne') (by exact_mod_cast hc.ne') le_rfl
  rcases le_total 0 u with ht|ht
  · rwa [abs_of_nonneg ht] at h
  rw [abs_of_nonpos ht,Rat.cast_neg] at h
  have hn : (u:K)≠0 := (Infinity12.j_order hv hb hc hu).ne
  rw [← neg_one_mul] at h
  exact h.cancel (Gauss.Jets.log_neg1 j) (neg_ne_zero.mpr one_ne_zero) hn le_rfl

theorem rational_square (j : Lift v E) (hv : Normal v q) (hq : q.Prime)
    (hb : 0<B) (hc : 0<C) (hu : |u|=(B:ℚ)/C)
    (h0 : B.factorization q=0 ∨ C.factorization q=0)
    (hm : B.factorization q+C.factorization q=m)
    (ht : t^2=(u:K)) : Log j t (-(rootCost q m)) := by
  have hh := Infinity12.j_order hv hb hc hu
  have hn : t≠0 := by intro h;apply hh.ne;rw [← ht,h];norm_num
  have h := ratio_log (rational_law j hv hq) hh
  rw [← ht] at h
  have s := normal_at hv
  have hd : Eqv v ((2:ℕ):K) (if q=2 then 1 else 0) := by simpa using s.two
  by_cases hq' : q=2
  · subst q
    by_cases he : m%2=0
    · have hl := even_ratio j hv hb hc (by omega) (by omega) hu
      rw [← ht] at hl
      exact (hl.root hn hd le_rfl).down (by simp [rootCost,he])
    exact (h.root hn hd (by norm_num)).down (by norm_num [rootCost,he])
  exact (h.root hn hd (by norm_num)).down (by simp [rootCost,hq'])

end FC.Jet
#print axioms FC.Jet.even_ratio
#print axioms FC.Jet.rational_square
