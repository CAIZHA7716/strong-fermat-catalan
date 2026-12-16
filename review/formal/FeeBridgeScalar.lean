import FeeBridgeTerms

/-! Scalar contacts of the original test a(z)a(z/q), integrated
against dz/z². Endpoints are ignored, as in the frequency partition. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set intervalIntegral Fees
variable {a b q : ℝ} {I J : Interval}

def window (I : Interval) := Ico I.2.1⁻¹ I.1⁻¹
def overlap (I J : Interval) (q : ℝ) := {z : ℝ | z ∈ window I ∧ z/q ∈ window J}

theorem rev_min (ha : 0<a) (hb : 0<b) : (min a b)⁻¹=max a⁻¹ b⁻¹ := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_left (inv_anti₀ ha h)]
  · rw [min_eq_right h,max_eq_right (inv_anti₀ hb h)]

theorem rev_max (ha : 0<a) (hb : 0<b) : (max a b)⁻¹=min a⁻¹ b⁻¹ := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_right (inv_anti₀ ha h)]
  · rw [max_eq_left h,min_eq_left (inv_anti₀ hb h)]

theorem overlap_eq (h : Proper I) (hj : Proper J) (hq : 0<q) :
    overlap I J q =
      Ico (min I.2.1 (J.2.1/q))⁻¹ (max I.1 (J.1/q))⁻¹ := by
  rw [rev_min h.right (div_pos hj.right hq),rev_max h.left (div_pos hj.left hq),
    inv_div,inv_div]
  ext z
  simp only [overlap,window,mem_ofPred_eq,mem_Ico,max_le_iff,lt_min_iff,
    le_div_iff₀ hq,div_lt_iff₀ hq]
  rw [mul_comm J.2.1⁻¹ q,mul_comm J.1⁻¹ q,←div_eq_mul_inv,←div_eq_mul_inv]
  tauto

def scalar (I J : Interval) (q : ℝ) :=
  ∫ z in overlap I J q, (I.2.2*J.2.2)/z^2

theorem cut_contact (ha : 0<a) (hb : 0<b) (r : ℝ) :
    (∫ z in Ico b⁻¹ a⁻¹, r/z^2) = r * max 0 (b-a) := by
  rw [integral_Ico_eq_integral_Ioo]
  rcases le_total a b with h|h
  · rw [← integral_Ioc_eq_integral_Ioo,← integral_of_le (inv_anti₀ ha h),
      max_eq_right (sub_nonneg.mpr h)]
    have t := reciprocal ha hb (fun _ => r)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at t
    exact t
  · rw [Ioo_eq_empty_of_le (inv_anti₀ hb h),setIntegral_empty,
      max_eq_left (sub_nonpos.mpr h),mul_zero]

theorem cut_integrable (ha : 0<a) (b r : ℝ) :
    IntegrableOn (fun z => r/z^2) (Ico a b) volume := by
  have hh : ContinuousOn (fun z : ℝ => r/z^2) (Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.pow 2)
    exact fun z hz => pow_ne_zero 2 (ha.trans_le hz.1).ne'
  exact hh.integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem scalar_eq (h : Proper I) (hj : Proper J) (hq : 0<q) :
    scalar I J q = Fees.finite I J q := by
  unfold scalar
  rw [overlap_eq h hj hq,cut_contact (lt_max_of_lt_left h.left)
    (lt_min h.right (div_pos hj.right hq))]
  rfl

theorem scalar_vanish (h : Proper I) (hj : Proper J) (hq : 5≤q) :
    scalar I J q = 0 := by
  have hp : 0<q := by linarith
  have he : J.2.1/q ≤ I.1 := by
    apply (div_le_iff₀ hp).mpr
    have h1 : (1:ℝ)/5*q ≤ I.1*q := mul_le_mul_of_nonneg_right h.1 hp.le
    linarith only [h1,hq,hj.2.2.1]
  have hle := (min_le_right I.2.1 _).trans (he.trans (le_max_left I.1 (J.1/q)))
  rw [scalar_eq h hj hp]
  change I.2.2*J.2.2*max 0 (min I.2.1 (J.2.1/q)-max I.1 (J.1/q))=0
  rw [max_eq_left (sub_nonpos.mpr hle),mul_zero]

/-- Only q = 2, 3 and 4 can contribute, including when the frequency
ratio is exactly 5. The q=4 summand carries log 2. -/
def primeSum (Q : ℕ → ℝ) :=
  ∑' p : ℕ, if Nat.Prime p then (∑' k : ℕ, Q (p^(k+1)))*log p else 0

theorem prime_truncate (Q : ℕ → ℝ) (cut : ∀ q, 5≤q → Q q=0) :
    primeSum Q = (Q 2 + Q 4)*log 2 + Q 3*log 3 := by
  have e2 : (∑' k : ℕ, Q (2^(k+1)))=Q 2+Q 4 := by
    rw [tsum_eq_sum (s:=({0,1} : Finset ℕ))]
    · norm_num
    intro k hk
    simp at hk
    apply cut
    exact le_trans (by decide : 5≤2^3) (pow_le_pow_right₀ (by decide) (by omega))
  have e3 : (∑' k : ℕ, Q (3^(k+1)))=Q 3 := by
    rw [tsum_eq_single 0]
    · norm_num
    intro k hk
    apply cut
    exact le_trans (by decide : 5≤3^2) (pow_le_pow_right₀ (by decide) (by omega))
  unfold primeSum
  rw [tsum_eq_sum (s:=({2,3} : Finset ℕ))]
  · simp only [Finset.sum_insert (by decide : (2:ℕ)∉({3}:Finset ℕ)),
      Finset.sum_singleton,Nat.prime_two,Nat.prime_three,ite_true,e2,e3,Nat.cast_ofNat]
  intro p h
  split
  · next hpr =>
    have hp : 5≤p := by
      simp at h
      have he : p≠4 := by intro he;subst p;exact (by decide : ¬Nat.Prime 4) hpr
      have := hpr.two_le
      omega
    have hz : (fun k : ℕ => Q (p^(k+1)))=fun _ => (0:ℝ) := by
      funext k
      exact cut _ (hp.trans (Nat.le_self_pow (by omega : k+1≠0) p))
    rw [hz,tsum_zero,zero_mul]
  · rfl

end FC.FeeBridge
#print axioms FC.FeeBridge.scalar_eq
#print axioms FC.FeeBridge.prime_truncate
