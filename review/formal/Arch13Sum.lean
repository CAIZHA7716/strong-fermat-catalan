import Arch13Logs

/-! Sum the exact hexagonal metric in four blocks of six points.
The permutation of the blocks may depend on the embedding. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.Infinity24.Sharp
open Jet Real
variable {K : Type} [Field K] [CharZero K] {z w j : K}
    {U : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K} {t : ℤ} {N : ℕ}

theorem six_block (pair : Eisen z w) (h : Split4 j U W) (φ : K →+* ℂ)
    (hj : 50000≤‖φ j‖) (i : Fin 4) :
    (∑ k, atEmb φ z w (U i k)) ≤ 6*(log 3/4) +
      (if 1≤‖φ (W i)‖ then log (64*‖φ j‖)+0.020418 else 1.003867) := by
  let bound := if 1≤‖φ (W i)‖ then log (64*‖φ j‖)+0.020418 else 1.003867
  have ha (k) : atEmb φ z w (U i k) ≤ log 3/4 + bound/6 := by
    have he : (‖φ (U i k)‖^2)^3=‖φ (W i)‖ := by
      rw [←pow_mul,←norm_pow,←map_pow,h.six]
    have ht : 3*log (1+‖φ (U i k)‖^2) ≤ bound := by
      unfold bound
      split
      next hx => exact large_log (mapped h φ i) hj hx (sq_nonneg _) he
      next hx => exact small_log (mapped h φ i) hj (lt_of_not_ge hx) (sq_nonneg _) he
    rw [atEmb,ellipsoid_eq pair,log_mul (by positivity) (by positivity),
      log_sqrt (by norm_num),add_comm (‖φ (U i k)‖^2)]
    linarith only [ht]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => ha k)).trans
  change _ ≤ 6*(log 3/4)+bound
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (PairIdx 3)=6 by simp [PairIdx],Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem four_blocks (pair : Eisen z w) (h : Split4 j U W) (φ : K →+* ℂ)
    (hj : 50000≤‖φ j‖) :
    (∑ i : Quad, atEmb φ z w (U i.1 i.2)) ≤
      log (64*‖φ j‖) + 24*(log 3/4 + 0.126335) := by
  have hs : ∑ i, φ (W i)=28-64*φ j := by
    rw [←map_sum,root_sum h,map_sub,map_mul,map_ofNat,map_ofNat]
  obtain ⟨σ,hσ⟩ := single (Y:=fun i => φ (W i)) hj hs (mapped h φ)
  rw [Fintype.sum_prod_type,←Equiv.sum_comp σ (fun i => ∑ k, atEmb φ z w (U i k))]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => six_block pair h φ hj (σ i))).trans
  simp_rw [hσ]
  rw [Fin.sum_univ_four]
  norm_num
  linarith

theorem image_norm (φ : K →+* ℂ) (t : ℤ) (N : ℕ) :
    ‖φ (((t:ℚ)/N:ℚ):K)‖ = (t.natAbs:ℝ)/N := by
  push_cast
  rw [map_div₀,map_intCast,map_natCast,norm_div,Complex.norm_natCast,
    Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs]

theorem sum_embedding13 (hN : 0<N) (hJ : 50000*N≤t.natAbs) (pair : Eisen z w)
    (h : Split4 (((t:ℚ)/N:ℚ):K) U W) (φ : K →+* ℂ) :
    (∑ i : Quad, atEmb φ z w (U i.1 i.2)) ≤
      lg t.natAbs - lg N + 24*(log 6/4 + 0.126335) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have ht : 0<(t.natAbs:ℝ) := by exact_mod_cast (show 0<t.natAbs by omega)
  have hj : 50000 ≤ ‖φ (((t:ℚ)/N:ℚ):K)‖ := by
    rw [image_norm,le_div_iff₀ hn]
    exact_mod_cast hJ
  have he := four_blocks pair h φ hj
  rw [image_norm,log_mul (by positivity) (by positivity),log_div ht.ne' hn.ne',
    show (64:ℝ)=2^6 by norm_num,log_pow,Nat.cast_ofNat] at he
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num),lg,lg]
  linarith only [he]

end FC.Fibre.Infinity24.Sharp
#print axioms FC.Fibre.Infinity24.Sharp.sum_embedding13
