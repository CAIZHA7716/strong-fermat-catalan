import Dual24Mahler
import Dual24Annulus

/-! The estimated height uses the raw leading coefficient −B.
Multiplying the local correction for the content and the row minimum
back into the total therefore cancels exactly log |B|. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen.Dual
open Real Jet Fibre.Infinity24

variable {K I : Type} [Field K] [Fintype I] {ι : Type*}
    {B C : ℤ} {M : ℕ} {z w : K} {U : I → K}

private theorem norm_int (x : ℤ) : ‖(x:ℂ)‖=(x.natAbs:ℝ) := by
  rw [Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs]

omit [Fintype I] in
private theorem mapped (hf : ∀ i, fiber (B:K) (C:K) (U i)) (φ : K →+* ℂ) :
    ∀ i, fiber (B:ℂ) (C:ℂ) (φ (U i)) := fun i => by
  simpa only [map_intCast] using (hf i).map φ

theorem coarse_embedding (hb : B≠0) (hbM : B.natAbs≤M) (hcM : C.natAbs≤M)
    (pair : Eisen z w) (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber (B:K) (C:K) (U i)) (φ : K →+* ℂ) :
    (∑ i, atEmb φ z w (U i)) ≤ lg M-lg B.natAbs+24*(log 2/2+log 3/4+0.337) := by
  have hb' : (B:ℂ)≠0 := by exact_mod_cast hb
  have h₁ : ‖(B:ℂ)‖≤(M:ℝ) := by rw [norm_int];exact_mod_cast hbM
  have h₂ : ‖(C:ℂ)‖≤(M:ℝ) := by rw [norm_int];exact_mod_cast hcM
  have he := norm_sum hb' hcard (φ.injective.comp hU) (mapped hf φ)
  have hm := measure_log h₁ h₂ hb'
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row_bound pair φ (U i))).trans
  simp only [Function.comp_apply] at he
  rw [Finset.sum_add_distrib,he,norm_int,Finset.sum_const,Finset.card_univ,hcard,
    nsmul_eq_mul,Nat.cast_ofNat,lg,lg]
  linarith only [hm]

theorem fine_embedding (hb : B≠0) (hc : C≠0) (hj : 50000*C.natAbs≤B.natAbs)
    (pair : Eisen z w) (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber (B:K) (C:K) (U i)) (φ : K →+* ℂ) :
    (∑ i, atEmb φ z w (U i)) ≤ 24*(log 2/2+log 3/4+1/143) := by
  have hb' : (B:ℂ)≠0 := by exact_mod_cast hb
  have hc' : (C:ℂ)≠0 := by exact_mod_cast hc
  have hj' : 50000*‖(C:ℂ)‖≤‖(B:ℂ)‖ := by rw [norm_int,norm_int];exact_mod_cast hj
  have he := log_norm_sum hb' hcard (φ.injective.comp hU) (mapped hf φ)
  simp only [Function.comp_apply] at he
  have h (i : I) : atEmb φ z w (U i) ≤ log ‖φ (U i)‖/2+(log 2/2+log 3/4+1/143) := by
    rw [atEmb,ellipsoid_eq pair,log_mul (by positivity) (by positivity),log_sqrt (by norm_num)]
    linarith only [large_log hb' hc' hj' (mapped hf φ i)]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans
  rw [Finset.sum_add_distrib,←Finset.sum_div,he,zero_div,zero_add,Finset.sum_const,
    Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat]

theorem weighted (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1)
    {D : ℝ} (h : ∀ σ : K →+* ℂ, (∑ i, atEmb σ z w (U i)) ≤ D) :
    (∑ i, ∑ a∈places, weight a * atEmb (φ a) z w (U i)) ≤ D := by
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=places) (fun a ha =>
    mul_le_mul_of_nonneg_left (h (φ a)) (nonneg a ha))).trans
  rw [←Finset.sum_mul,unit,one_mul]

theorem combined_coarse (hb : B≠0) (hbM : B.natAbs≤M) (hcM : C.natAbs≤M)
    (pair : Eisen z w) (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber (B:K) (C:K) (U i))
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1)
    (row adjust : I → ℝ) (hfin : (∑ i, adjust i)-(∑ i, row i) ≤ lg B.natAbs) :
    (∑ i, ((∑ a∈places, weight a * atEmb (φ a) z w (U i))-row i))+(∑ i, adjust i) ≤
      (Fintype.card I:ℝ)*(lg M/24+log 2/2+log 3/4+0.337) := by
  have h := weighted φ places weight nonneg unit (coarse_embedding hb hbM hcM pair hcard hU hf)
  rw [Finset.sum_sub_distrib,hcard,Nat.cast_ofNat]
  linarith only [h,hfin]

theorem combined_fine (hb : B≠0) (hc : C≠0) (hj : 50000*C.natAbs≤B.natAbs)
    (pair : Eisen z w) (hcard : Fintype.card I=24) (hU : Function.Injective U)
    (hf : ∀ i, fiber (B:K) (C:K) (U i))
    (φ : ι → K →+* ℂ) (places : Finset ι) (weight : ι → ℝ)
    (nonneg : ∀ a∈places, 0≤weight a) (unit : ∑ a∈places, weight a=1)
    (row adjust : I → ℝ) (hfin : (∑ i, adjust i)-(∑ i, row i) ≤ lg B.natAbs) :
    (∑ i, ((∑ a∈places, weight a * atEmb (φ a) z w (U i))-row i))+(∑ i, adjust i) ≤
      (Fintype.card I:ℝ)*(lg B.natAbs/24+log 2/2+log 3/4+0.007) := by
  have h := weighted φ places weight nonneg unit (fine_embedding hb hc hj pair hcard hU hf)
  rw [Finset.sum_sub_distrib,hcard,Nat.cast_ofNat]
  linarith only [h,hfin]

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.combined_coarse
#print axioms FC.Thirteen.Dual.combined_fine
