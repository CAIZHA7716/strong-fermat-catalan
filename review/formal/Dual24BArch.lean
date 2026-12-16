import Arch13

/-! The two-cover argument forces a large separation at any putative
solution above the final cutoff. This sharpens the real error in the
original 24-point comparison, without changing its local estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.Infinity24.Distant
open Jet Real Sharp
variable {x J : ℂ} {z : ℝ}

theorem small (h : Poles.fibre x J) (hj : 300000000000≤‖J‖) (hx : ‖x‖<1) :
    ‖x‖ < (0.070:ℝ)^3 := by
  have ht : 64*‖J‖*‖x‖^3 ≤ (‖x‖+1)*(9+‖x‖)^3 := by
    have hu := congrArg norm h
    rw [norm_mul,norm_pow,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat] at hu
    rw [←hu]
    have ha := norm_sub_le x 1
    have hb := norm_sub_le (9:ℂ) x
    rw [norm_one] at ha
    rw [Complex.norm_ofNat] at hb
    exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hb 3) (by positivity) (by positivity)
  by_contra! h₀
  have h₁ := mul_le_mul_of_nonneg_right h₀ (norm_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right h₀ (sq_nonneg ‖x‖)
  have h₃ := mul_le_mul_of_nonneg_right hx.le (pow_nonneg (norm_nonneg x) 3)
  have h₄ := mul_le_mul_of_nonneg_right hj (pow_nonneg (norm_nonneg x) 3)
  linarith only [ht,h₀,h₁,h₂,h₃,h₄]

theorem small_log (h : Poles.fibre x J) (hj : 300000000000≤‖J‖) (hx : ‖x‖<1)
    (hz : 0≤z) (he : z^3=‖x‖) : 3*log (1+z) ≤ 0.210 := by
  have ha : z ≤ 0.070 := by
    by_contra! hgt
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.070) hgt.le 3
    rw [he] at hu
    exact (Distant.small h hj hx).not_ge hu
  linarith only [ha,log_le_sub_one_of_pos (by positivity : 0<1+z)]

theorem large_log (h : Poles.fibre x J) (hj : 300000000000≤‖J‖) (hx : 1≤‖x‖)
    (hz : 0≤z) (he : z^3=‖x‖) :
    3*log (1+z) ≤ log (64*‖J‖) + 0.000121 := by
  obtain ⟨_,h₂⟩ := large h (by linarith only [hj]) hx
  have hmaj : 25000^3 ≤ ‖x‖ := by
    have ht := norm_sub_le (x+64*J) x
    rw [add_sub_cancel_left,norm_mul,Complex.norm_ofNat] at ht
    linarith only [coarse h hx,ht,hj]
  have h₃ : 25000≤z := by
    by_contra! hz'
    have ht := pow_lt_pow_left₀ hz' hz (by decide : (3:ℕ)≠0)
    rw [he] at ht
    exact hmaj.not_gt ht
  have hp : 0<z := by linarith
  have hj' : 0<64*‖J‖ := by linarith
  have h₄ := log_le_sub_one_of_pos (div_pos (by positivity : 0<1+z) hp)
  have h₅ : (1+z)/z ≤ 1+1/25000 := (div_le_iff₀ hp).mpr (by linarith)
  have h₆ := log_le_sub_one_of_pos (div_pos (pow_pos hp 3) hj')
  have h₇ : z^3/(64*‖J‖) ≤ 1+29/19200000000000 := (div_le_iff₀ hj').mpr
    (by linarith only [h₂,he,hj])
  rw [log_div (by positivity) hp.ne'] at h₄
  rw [log_div (by positivity) hj'.ne',log_pow,Nat.cast_ofNat] at h₆
  linarith only [h₄,h₅,h₆,h₇]

section
variable {K : Type} [Field K] [CharZero K] {ζ w j : K}
    {U : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K} {t : ℤ} {N : ℕ} {ι : Type*}

theorem six_block (pair : Eisen ζ w) (h : Split4 j U W) (φ : K →+* ℂ)
    (hj : 300000000000≤‖φ j‖) (i : Fin 4) :
    (∑ k, atEmb φ ζ w (U i k)) ≤ 6*(log 3/4) +
      (if 1≤‖φ (W i)‖ then log (64*‖φ j‖)+0.000121 else 0.210) := by
  let bound := if 1≤‖φ (W i)‖ then log (64*‖φ j‖)+0.000121 else 0.210
  have ha (k) : atEmb φ ζ w (U i k) ≤ log 3/4 + bound/6 := by
    have he : (‖φ (U i k)‖^2)^3=‖φ (W i)‖ := by
      rw [←pow_mul,←norm_pow,←map_pow,h.six]
    have ht : 3*log (1+‖φ (U i k)‖^2) ≤ bound := by
      unfold bound
      split
      next hx => exact Distant.large_log (mapped h φ i) hj hx (sq_nonneg _) he
      next hx => exact Distant.small_log (mapped h φ i) hj (lt_of_not_ge hx) (sq_nonneg _) he
    rw [atEmb,ellipsoid_eq pair,log_mul (by positivity) (by positivity),
      log_sqrt (by norm_num),add_comm (‖φ (U i k)‖^2)]
    linarith only [ht]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => ha k)).trans
  change _ ≤ 6*(log 3/4)+bound
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (PairIdx 3)=6 by simp [PairIdx],Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem four_blocks (pair : Eisen ζ w) (h : Split4 j U W) (φ : K →+* ℂ)
    (hj : 300000000000≤‖φ j‖) :
    (∑ i : Quad, atEmb φ ζ w (U i.1 i.2)) ≤
      log (64*‖φ j‖) + 24*(log 3/4 + 0.02626) := by
  have hs : ∑ i, φ (W i)=28-64*φ j := by
    rw [←map_sum,root_sum h,map_sub,map_mul,map_ofNat,map_ofNat]
  obtain ⟨σ,hσ⟩ := single (Y:=fun i => φ (W i)) (by linarith only [hj]) hs (mapped h φ)
  rw [Fintype.sum_prod_type,←Equiv.sum_comp σ (fun i => ∑ k, atEmb φ ζ w (U i k))]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Distant.six_block pair h φ hj (σ i))).trans
  simp_rw [hσ]
  rw [Fin.sum_univ_four]
  norm_num
  linarith

theorem sum_embedding13 (hN : 0<N) (hJ : 300000000000*N≤t.natAbs) (pair : Eisen ζ w)
    (h : Split4 (((t:ℚ)/N:ℚ):K) U W) (φ : K →+* ℂ) :
    (∑ i : Quad, atEmb φ ζ w (U i.1 i.2)) ≤
      lg t.natAbs - lg N + 24*(log 6/4 + 0.02626) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have ht : 0<(t.natAbs:ℝ) := by exact_mod_cast (show 0<t.natAbs by omega)
  have hj : 300000000000 ≤ ‖φ (((t:ℚ)/N:ℚ):K)‖ := by
    rw [image_norm,le_div_iff₀ hn]
    exact_mod_cast hJ
  have he := Distant.four_blocks pair h φ hj
  rw [image_norm,log_mul (by positivity) (by positivity),log_div ht.ne' hn.ne',
    show (64:ℝ)=2^6 by norm_num,log_pow,Nat.cast_ofNat] at he
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num),lg,lg]
  linarith only [he]

theorem weighted13Sharp (hN : 0<N) (hJ : 300000000000*N≤t.natAbs)
    (pair : Eisen ζ w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1) :
    (∑ i : Quad, ∑ a∈places, weight a * atEmb (φ a) ζ w (U i.1 i.2)) ≤
      lg t.natAbs - lg N + 24*(log 6/4 + 0.02626) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=places) (fun a ha =>
    mul_le_mul_of_nonneg_left (sum_embedding13 hN hJ pair h (φ a)) (nonneg a ha))).trans
  rw [← Finset.sum_mul,unit,one_mul]

theorem combined13Sharp (hN : 0<N) (hJ : 300000000000*N≤t.natAbs)
    (pair : Eisen ζ w) (h : Split4 (((t:ℚ)/N:ℚ):K) U W)
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1)
    (row adjust : Quad → ℝ)
    (hfin : (∑ i, adjust i)-(∑ i, row i) ≤ lg N) :
    (∑ i : Quad, ((∑ a∈places, weight a * atEmb (φ a) ζ w (U i.1 i.2))-row i))+
      (∑ i, adjust i) ≤ (Fintype.card Quad:ℝ)*(lg t.natAbs/24 + log 6/4 + 0.02626) := by
  have h₀ : Fintype.card Quad=24 := by simp [Quad,PairIdx]
  rw [Finset.sum_sub_distrib,h₀,Nat.cast_ofNat]
  linarith only [hfin,Distant.weighted13Sharp hN hJ pair h φ places weight nonneg unit]

end
end FC.Fibre.Infinity24.Distant
#print axioms FC.Fibre.Infinity24.Distant.combined13Sharp
