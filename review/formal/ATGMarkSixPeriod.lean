import ATGMarkSixRaw

/-! The exact complete-block formulae for the elementary terms. The same arithmetic-progression identity is used again with period two for the odd residue weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

theorem multiples {d : ℕ} (hd : 0<d) (L : ℕ) (f : ℕ → ℝ) :
    (∑ i∈Icc 1 (d*L), if d∣i then f i else 0) = ∑ i∈Icc 1 L, f (d*i) := by
  rw [←sum_filter]
  symm
  apply sum_nbij' (fun i => d*i) (fun i => i/d)
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hl,Nat.mul_le_mul_left d hu⟩,
      dvd_mul_right d _⟩
  · intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl h) hd,
      (Nat.div_le_div_right hu).trans (Nat.mul_div_cancel_left _ hd).le⟩
  · intro i _
    exact Nat.mul_div_cancel_left _ hd
  · intro i hi
    exact Nat.mul_div_cancel' (mem_filter.mp hi).2
  · intro _ _
    rfl

theorem δ_sum (L : ℕ) (f : ℕ → ℝ) :
    (∑ i∈Icc 1 (6*L), δ i*f i) =
      (∑ i∈Icc 1 (6*L), f i)-6*∑ i∈Icc 1 L, f (6*i) := by
  rw [←multiples (by decide : 0<6) L f,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold δ
  split <;> ring

theorem log_part (n : ℕ) : (∑ m∈Icc 1 n,log m)=lf n := by
  induction n with
  | zero => norm_num [lf]
  | succ n ih => rw [sum_Icc_succ_top (by omega),ih,fact_step,Nat.cast_succ]

theorem ρ_block (L : ℕ) : ρ (6*L)=H₀ (6*L)-H₀ L := by
  have h := δ_sum L (fun i => 1/(i:ℝ))
  simp only [mul_one_div] at h
  rw [ρ,h,H₀,H₀,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hp : 0 < i := (mem_Icc.mp hi).1
  push_cast
  field_simp

def logPart (n : ℕ) := ∑ i∈Icc 1 n,log i/i

theorem Q_block (L : ℕ) :
    Q (6*L) = logPart (6*L) - logPart L - ell*H₀ L := by
  have h := δ_sum L (fun i => log i/i)
  simp only [←mul_div_assoc] at h
  rw [Q,h,logPart,logPart,H₀,sub_sub,mul_sum,mul_sum,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hp : 0 < i := (mem_Icc.mp hi).1
  push_cast
  rw [ell,log_mul (by positivity) (by positivity)]
  field_simp
  ring

theorem b_block (L : ℕ) :
    bLog (6*L) = 6*(lf L + L*ell) - lf (6*L) := by
  rw [bLog,δ_sum L (fun i => log i),log_part,neg_sub]
  congr 2
  have h : (∑ i∈Icc 1 L,log (6*i:ℕ)) =
      (∑ i∈Icc 1 L,log i) + ∑ _i∈Icc 1 L,ell := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hp : 0 < i := (mem_Icc.mp hi).1
    push_cast
    rw [ell,log_mul (by positivity) (by positivity),add_comm]
  rw [h,log_part,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]

theorem D_block (L : ℕ) : D (6*L) = -bLog (6*L) := by
  rw [D,bLog,neg_neg]
  apply sum_congr rfl
  intro i hi
  have hu := (mem_Icc.mp hi).2
  simp only [δ,show (6∣6*L-i)↔6∣i by omega]

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.ρ_block
#print axioms FC.Fibre.ATG.H.Six.Q_block
#print axioms FC.Fibre.ATG.H.Six.b_block
#print axioms FC.Fibre.ATG.H.Six.D_block
