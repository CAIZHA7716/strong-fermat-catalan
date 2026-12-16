import ATGMarkSixKernel

/-! Off-diagonal logarithms as a single centered difference at the truncation point. The missing zero-index term is −5 log m. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

def D (k : ℕ) := part k (fun i => δ (k-i)*log i)
def centered (T : ℕ) := ∑ m∈Icc 1 T,δ m/m*(D (T-m)-D (T+m))
def Q (T : ℕ) := ∑ m∈Icc 1 T,δ m*log m/m

theorem part_split {a b : ℕ} (h : a≤b) (f : ℕ → ℝ) :
    part b f=part a f+part (b-a) (fun i => f (a+i)) := by
  induction b, h using Nat.le_induction with
  | base => simp [part]
  | succ b h ih =>
    rw [part_step,ih,show b+1-a=b-a+1 by omega,part_step _ (fun i => f (a+i)),
      show a+(b-a+1)=b+1 by omega,add_assoc]

theorem part_flip (n : ℕ) (f : ℕ → ℝ) : part n f=part n (fun i => f (n+1-i)) := by
  apply sum_nbij' (fun i => n+1-i) (fun i => n+1-i)
  all_goals
    intro i hi
    simp only [mem_Icc] at hi ⊢
    first | omega | rw [show n+1-(n+1-i)=i by omega]

theorem diff_high {m T : ℕ} (h : 6∣T) (hm : m≤T) :
    part T (fun n => δ n*log (n-m:ℕ)) = D (T-m) := by
  rw [part_split hm,show part m (fun n => δ n*log (n-m:ℕ))=0 by
    apply sum_eq_zero
    intro i hi
    simp [Nat.sub_eq_zero_of_le (mem_Icc.mp hi).2],zero_add]
  apply sum_congr rfl
  intro i hi
  obtain ⟨_,hi⟩ := mem_Icc.mp hi
  have he : δ (m+i)=δ (T-m-i) := by
    simp only [δ,show (6∣m+i)↔6∣T-m-i by omega]
  simp only [he,Nat.add_sub_cancel_left]

theorem diff_low {m T : ℕ} (h : 0<m) (hm : m≤T) :
    part T (fun n => δ n*log (m-n:ℕ)) = D m + 5*log m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [part_split (show j≤T by omega),show
    part (T-j) (fun i => δ (j+i)*log (j+1-(j+i):ℕ))=0 by
      apply sum_eq_zero
      intro i hi
      have hu : 1 ≤ i := (mem_Icc.mp hi).1
      simp [show j+1-(j+i)=0 by omega],add_zero,part_flip,D,part_step]
  have he : part j (fun i => δ (j+1-i)*log (j+1-(j+1-i):ℕ)) =
      part j (fun i => δ (j+1-i)*log i) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨_,hi⟩ := mem_Icc.mp hi
    simp only [show j+1-(j+1-i)=i by omega]
  rw [he,Nat.sub_self,show δ 0 = -5 by norm_num [δ]]
  ring

theorem add_high {T : ℕ} (h : 6∣T) (m : ℕ) :
    part T (fun n => δ n*log (m+n:ℕ)) = D (T+m)-D m := by
  rw [D,D,part_split (show m≤T+m by omega),Nat.add_sub_cancel]
  have he : part m (fun i => δ (T+m-i)*log i) = part m (fun i => δ (m-i)*log i) := by
    apply sum_congr rfl
    intro i hi
    have hm := (mem_Icc.mp hi).2
    simp only [δ,show (6∣T+m-i)↔6∣m-i by omega]
  rw [he,add_sub_cancel_left]
  apply sum_congr rfl
  intro n hn
  have hu := (mem_Icc.mp hn).2
  simp only [δ,show (6∣T+m-(m+n))↔6∣n by omega]

theorem cross_row {m T : ℕ} (h : 6∣T) (hm : 0<m) (hx : m≤T) :
    part T (cross m) = δ m/m*(D (T-m)-D (T+m))-5*(δ m*log m/m) := by
  have he : part T (cross m)=δ m*ξ m*
      (part T (fun n => δ n*log (n-m:ℕ)) - part T (fun n => δ n*log (m-n:ℕ))
        - part T (fun n => δ n*log (m+n:ℕ))) := by
    simp only [part,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro n _
    unfold cross diff
    ring
  rw [he,diff_high h hx,diff_low hm hx,add_high h,ξ]
  ring

theorem cross_eq {T : ℕ} (h : 6∣T) :
    square T cross=centered T-5*Q T := by
  rw [square,centered,Q,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  exact cross_row h (mem_Icc.mp hm).1 (mem_Icc.mp hm).2

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.cross_eq
