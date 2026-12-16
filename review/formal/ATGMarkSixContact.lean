import ATGMarkSixFactor
import ATGMarkSixTerms

/-! A prime power only samples the constant value on an integer cell. Truncate both infinite sums exactly, then use Legendre's formula. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Set MeasureTheory

def cellWeight (m : ℕ) := w m*(ξ m-ξ (m+1))

theorem cellOrdered {m : ℕ} (hm : 0<m) : Box.Ordered (Trace.cell m) := by
  have hp : 0<(m:ℝ) := by positivity
  change 0<((m:ℝ)+1)⁻¹ ∧ ((m:ℝ)+1)⁻¹<(m:ℝ)⁻¹
  exact ⟨by positivity,inv_strictAnti₀ hp (by linarith)⟩

theorem contact_sum (N q : ℕ) :
    Hcontact (Trace.pieces N) q =
      ∑ m∈Finset.Icc 1 N,cellWeight m*w (m/q) := by
  let F (m : ℕ) (z : ℝ) := oneAt (Trace.cell m) z /z^2*w (m/q)
  have he (z : ℝ) : orderAt (Trace.pieces N) z*orderAt (Trace.pieces N) (z/q)/z^2 =
      ∑ m∈Finset.Icc 1 N,F m z := by
    rw [Trace.at_pieces N (z/q),Trace.t,Nat.floor_div_natCast,orderAt,
      pieces_sum,Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp hm
    unfold F
    rw [Trace.at_cell hm₁]
    by_cases h : ⌊z⌋₊=m
    · rw [ite_eq_left h,h,ite_eq_left ((Nat.div_le_self _ _).trans hm₂),w]
      ring
    simp [h]
  have hv (m : ℕ) (hm : m∈Finset.Icc 1 N) := firstMoment (cellOrdered (Finset.mem_Icc.mp hm).1)
  have hi (m : ℕ) (hm : m∈Finset.Icc 1 N) :
      Integrable (F m) (volume.restrict (Ioi (0:ℝ))) := (hv m hm).1.mul_const _
  simp only [Hcontact,he]
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro m hm
  unfold F
  rw [integral_mul_const,(hv m hm).2]
  simp only [edge,id_eq,Trace.cell,cellWeight,w,ξ,Nat.cast_add,Nat.cast_one]

theorem contact_zero {N q : ℕ} (h : N<q) : Hcontact (Trace.pieces N) q=0 := by
  rw [contact_sum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [Nat.div_eq_of_lt ((Finset.mem_Icc.mp hm).2.trans_lt h),w_zero,mul_zero]

theorem charge_cell (N : ℕ) :
    charges (Trace.pieces N) = ∑ m∈Finset.Icc 1 N,cellWeight m*accum m := by
  have ht (p : ℕ) (hp : p.Prime) :
      (∑' k : ℕ, Hcontact (Trace.pieces N) ((p^(k+1):ℕ):ℝ)) =
        ∑ k∈Finset.range N, Hcontact (Trace.pieces N) ((p^(k+1):ℕ):ℝ) := by
    apply tsum_eq_sum
    intro k hk
    rw [Finset.mem_range,not_lt] at hk
    exact contact_zero (lt_of_lt_of_le
      ((hk.trans (Nat.le_succ _)).trans_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left hp.two_le _))
  have hs (p : ℕ) (hp : p∉primes N) :
      (if Nat.Prime p then
        (∑' k : ℕ,Hcontact (Trace.pieces N) ((p^(k+1):ℕ):ℝ))*log p else 0) = 0 := by
    split
    next h =>
      have h₁ : N<p := by
        by_contra! hu
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
      have h₂ (k : ℕ) :
          Hcontact (Trace.pieces N) ((p^(k+1):ℕ):ℝ)=0 :=
        contact_zero (h₁.trans_le (Nat.le_self_pow (by omega) p))
      simp only [h₂,tsum_zero,zero_mul]
    rfl
  rw [charges,primeSum,tsum_eq_sum hs]
  calc
    _ = ∑ p∈primes N,∑ m∈Finset.Icc 1 N,
        cellWeight m*((∑ k∈Finset.range N,w (m/p^(k+1)))*log p) := by
      apply Finset.sum_congr rfl
      intro p hp
      have h := (Finset.mem_filter.mp hp).2
      rw [ite_eq_left h,ht p h]
      simp_rw [contact_sum]
      rw [Finset.sum_comm,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [←Finset.mul_sum,mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [←Finset.mul_sum,convolution (Finset.mem_Icc.mp hm).2]

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.charge_cell
