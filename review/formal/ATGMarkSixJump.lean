import ATGMarkTrace
import ATGMarkSixBase

/-! The cutoff T is a multiple of six. Its jump of −5 is included. Keeping the endpoint is essential in the two summations by parts. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

def w (m : ℕ) := (Trace.digits m:ℝ)
def δ (m : ℕ) : ℝ := if 6∣m then -5 else 1
def oddWeight (m : ℕ) : ℝ := if 6∣m then 0 else 6-2*w m
def ξ (m : ℕ) := (m:ℝ)⁻¹

theorem δ_eq (m : ℕ) : δ m=1-6*(if 6∣m then 1 else 0) := by
  unfold δ
  split <;> norm_num

theorem w_zero : w 0 = 0 := by norm_num [w,Trace.digits]
theorem w_six {T : ℕ} (hT : 6∣T) : w T = 0 := by
  rw [w,Trace.digits,Nat.mod_eq_zero_of_dvd hT,Nat.cast_zero]

theorem jump (m : ℕ) : w (m+1) = w m + δ (m+1) := by
  rw [δ]
  split
  next h =>
    rw [w_six h,w,Trace.digits,show m%6=5 by omega]
    norm_num
  next h =>
    rw [w,w,Trace.digits,Trace.digits,show (m+1)%6=m%6+1 by omega]
    push_cast
    rfl

theorem δ_partial (n : ℕ) : (∑ m∈Icc 1 n,δ m) = w n := by
  induction n with
  | zero => simp [w_zero]
  | succ n ih => rw [sum_Icc_succ_top (by omega),ih,jump]

theorem δ_total {T : ℕ} (hT : 6∣T) : (∑ m∈Icc 1 T,δ m) = 0 :=
  (δ_partial T).trans (w_six hT)

theorem odd_eq (m : ℕ) : (2*w m-δ m)*δ m=5*δ m-oddWeight m := by
  by_cases h : 6∣m
  · norm_num [w_six h,δ,oddWeight,h]
  simp only [δ,oddWeight,h,ite_false]
  ring

theorem prior_eq (m : ℕ) : -w m = -5/2+(δ (m+1)+oddWeight (m+1))/2 := by
  have hj := jump m
  by_cases h : 6∣m+1
  · simp only [w_six h,δ,oddWeight,h,ite_true] at hj ⊢
    linarith
  simp only [δ,oddWeight,h,ite_false] at hj ⊢
  linarith

theorem partial_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Icc 1 n, w m*(f m-f (m+1))) =
    (∑ m ∈ Icc 1 n, δ m*f m)-w n*f (n+1) := by
  induction n with
  | zero => simp [w_zero]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),ih,jump]
    ring

theorem sum_jumps {N : ℕ} (h : 6∣N+1) (f : ℕ → ℝ) :
    (∑ m ∈ Icc 1 N, w m*(f m-f (m+1))) =
    ∑ m ∈ Icc 1 (N+1), δ m*f m := by
  have hδ : δ (N+1) = - w N := by linarith [jump N,w_six h]
  rw [partial_sum,sum_Icc_succ_top (by omega),hδ]
  ring

theorem pieces_sum (n : ℕ) (f : Interval → ℝ) :
    ((Trace.pieces n).map f).sum=∑ m∈Icc 1 n,f (Trace.cell m) := by
  induction n with
  | zero => simp [Trace.pieces]
  | succ n ih =>
    rw [Trace.pieces,List.map_cons,List.sum_cons,ih,sum_Icc_succ_top (by omega),add_comm]

def edge (f : ℝ → ℝ) (I : Interval) := I.2.2*(f I.2.1-f I.1)

theorem edges {N : ℕ} (h : 6∣N+1) (f : ℝ → ℝ) :
    ((Trace.pieces N).map (edge f)).sum=∑ m∈Icc 1 (N+1),δ m*f (ξ m) := by
  rw [pieces_sum,← sum_jumps h (fun m => f (ξ m))]
  simp only [edge,Trace.cell,w,ξ,Nat.cast_add,Nat.cast_one]

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.sum_jumps
#print axioms FC.Fibre.ATG.H.Six.edges
