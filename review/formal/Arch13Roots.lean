import HeightInfinity24

/-! Isolating the large quartic root. The third finite difference
of the given factorization gives the sum of all four roots, counting
multiplicity. A uniform bound on the residuals then determines the
number of roots of norm at least one. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Fibre.Infinity24.Sharp
open Jet
variable {K : Type} [Field K] [CharZero K] {ι : Type}
    {U : Fin 4 → ι → K} {W : Fin 4 → K} {j : K}

/-- The third finite difference at -1,0,1,2 kills the quadratic part. -/
theorem root_sum (h : Split4 j U W) :
    ∑ i, W i = 28 - 64*j := by
  rw [Fin.sum_univ_four]
  linear_combination (1/6)*h.factors (-1) - (1/2)*h.factors 0
    + (1/2)*h.factors 1 - (1/6)*h.factors 2

theorem mapped (h : Split4 j U W) (φ : K →+* ℂ) (i : Fin 4) :
    Poles.fibre (φ (W i)) (φ j) := by
  have he := congrArg φ (h.fibre i)
  simpa only [Poles.fibre,map_pow,map_mul,map_sub,map_one,map_ofNat] using he

variable {x J : ℂ}

theorem residual (h : Poles.fibre x J) :
    ‖x+64*J‖*‖x‖^3 ≤ 28*‖x‖^3 + 270*‖x‖^2 + 972*‖x‖ + 729 := by
  have he : (x+64*J)*x^3=28*x^3-270*x^2+972*x-729 := by
    unfold Poles.fibre at h
    linear_combination -h
  rw [←norm_pow,←norm_mul,he]
  have hh := norm_sub_le (28*x^3-270*x^2+972*x) 729
  have ha := norm_add_le (28*x^3-270*x^2) (972*x)
  have hs := norm_sub_le (28*x^3) (270*x^2)
  simp only [norm_mul,norm_pow,Complex.norm_ofNat] at hh ha hs ⊢
  linarith only [hh,ha,hs]

theorem coarse (h : Poles.fibre x J) (hx : 1≤‖x‖) : ‖x+64*J‖≤1999 := by
  have ha : 0<‖x‖ := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos ha 3)
  have h₂ : ‖x‖ ≤ ‖x‖^2 := by nlinarith
  have h₃ : ‖x‖^2 ≤ ‖x‖^3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) hx
  linarith only [residual h,hx,h₂,h₃]

theorem large (h : Poles.fibre x J) (hj : 50000 ≤ ‖J‖) (hx : 1≤‖x‖) :
    147^3 ≤ ‖x‖ ∧ ‖x‖ ≤ 64*‖J‖ + 29 := by
  have hb : 64*‖J‖ ≤ ‖x+64*J‖+‖x‖ := by
    have hh := norm_sub_le (x+64*J) x
    rw [add_sub_cancel_left,norm_mul,Complex.norm_ofNat] at hh
    exact hh
  have hl : 147^3 ≤ ‖x‖ := by linarith only [hj,hb,coarse h hx]
  have ht : ‖x+64*J‖ ≤ 29 := by
    apply le_of_mul_le_mul_right _ (pow_pos (show 0<‖x‖ by linarith) 3)
    have h₁ := mul_le_mul_of_nonneg_right hl (norm_nonneg x)
    have h₂ := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x‖)
    linarith only [residual h,hl,h₁,h₂]
  have hh := norm_sub_le (x+64*J) (64*J)
  rw [add_sub_cancel_right,norm_mul,Complex.norm_ofNat] at hh
  exact ⟨hl,by linarith only [hh,ht]⟩

theorem indicator (h : Poles.fibre x J) :
    ‖x+↑(if 1≤‖x‖ then (1:ℕ) else 0)*(64*J)‖ ≤ 1999 := by
  split
  next hx => simpa using coarse h hx
  next hx => simp;linarith

theorem single {Y : Fin 4 → ℂ}
    (hj : 50000≤‖J‖) (hs : ∑ i, Y i = 28-64*J)
    (hf : ∀ i, Poles.fibre (Y i) J) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, 1≤‖Y (σ i)‖ ↔ i=0 := by
  let count := ∑ i, if 1≤‖Y i‖ then (1:ℕ) else 0
  have ht : ‖28+((count:ℂ)-1)*(64*J)‖ ≤ 4*1999 := by
    have he : (28:ℂ)+((count:ℂ)-1)*(64*J)=
        ∑ i, (Y i+↑(if 1≤‖Y i‖ then (1:ℕ) else 0)*(64*J)) := by
      rw [Finset.sum_add_distrib,hs,←Finset.sum_mul,←Nat.cast_sum]
      unfold count
      ring
    rw [he]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun i _ => indicator (hf i))).trans
    norm_num
  have hc : count=1 := by
    by_contra hn
    have hh : 1≤‖(count:ℂ)-1‖ := by
      by_cases hz : count=0
      · norm_num [hz]
      have hl : 1≤count-1 := by omega
      have he : (count:ℂ)-1=↑(count-1:ℕ) := by
        rw [Nat.cast_sub (show 1≤count by omega),Nat.cast_one]
      rw [he,Complex.norm_natCast]
      exact_mod_cast hl
    have hm := norm_sub_le (28+((count:ℂ)-1)*(64*J)) 28
    rw [add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat] at hm
    linarith only [hm,ht,mul_le_mul hh hj (by norm_num) (norm_nonneg _)]
  apply one_four (fun i => 1≤‖Y i‖)
  rwa [←show count=_ from Fin.sum_univ_four (fun i => if 1≤‖Y i‖ then (1:ℕ) else 0)]

end FC.Fibre.Infinity24.Sharp
#print axioms FC.Fibre.Infinity24.Sharp.single
