import ATGMarkSixJump

/-! Discrete summation by parts for a kernel of the larger of two indices. The corner is included just once. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Six
open Real FeeBridge Fees Finset

def part (n : ℕ) (f : ℕ → ℝ) := ∑ m∈Icc 1 n,f m
def square (n : ℕ) (F : ℕ → ℕ → ℝ) := ∑ m∈Icc 1 n,∑ k∈Icc 1 n,F m k
def border (f g : ℕ → ℝ) (n : ℕ) :=
   part n f*g n + f n*part n g - f n*g n

theorem part_step (n : ℕ) (f : ℕ → ℝ) :
    part (n+1) f=part n f+f (n+1) := sum_Icc_succ_top (by omega) _

theorem part_δ (n : ℕ) : part n δ=w n := δ_partial n

theorem part_one (n : ℕ) : part n (fun _ => 1)=(n:ℝ) := by
  induction n with
  | zero => simp [part]
  | succ n ih => rw [part_step,ih,Nat.cast_succ]

theorem square_step (n : ℕ) (F : ℕ → ℕ → ℝ) :
    square (n+1) F = square n F + part n (fun i => F i (n+1)) +
      part n (F (n+1)) + F (n+1) (n+1) := by
  simp only [square,part,sum_Icc_succ_top (by omega : 1≤n+1),sum_add_distrib]
  ring

theorem border_step (n : ℕ) (f g : ℕ → ℝ) :
    border f g (n+1) = part n f*g (n+1)+f (n+1)*part n g+f (n+1)*g (n+1) := by
  rw [border,part_step,part_step]
  ring

theorem max_square (n : ℕ) (f g h : ℕ → ℝ) :
    square n (fun m k => f m*g k*h (max m k)) =
      part n (fun m => border f g m*h m) := by
  induction n with
  | zero => simp [square,part]
  | succ n ih =>
    have h₁ : part n (fun i => f i*g (n+1)*h (max i (n+1))) =
        part n f*g (n+1)*h (n+1) := by
      rw [part,part,sum_mul,sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [max_eq_right ((mem_Icc.mp hi).2.trans (Nat.le_succ _))]
    have h₂ : part n (fun i => f (n+1)*g i*h (max (n+1) i)) =
        f (n+1)*part n g*h (n+1) := by
      rw [part,part,mul_sum,sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [max_eq_left ((mem_Icc.mp hi).2.trans (Nat.le_succ _))]
    rw [square_step,ih,h₁,h₂,max_self,part_step,border_step]
    ring

theorem max_parts (n : ℕ) (f g h : ℕ → ℝ) :
    part n (fun m => border f g m*h m) =
       part n (fun m => part m f*part m g*(h m-h (m+1))) +
         part n f*part n g*h (n+1) := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    rw [part_step,ih,part_step _ (fun m => part m f*part m g*(h m-h (m+1))),
      border_step,part_step n f,part_step n g]
    ring

theorem square_congr {n : ℕ} {F G : ℕ → ℕ → ℝ}
    (h : ∀ m : ℕ, 0<m → ∀ k : ℕ, 0<k → F m k=G m k) :
    square n F=square n G := by
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro k hk
  exact h m (mem_Icc.mp hm).1 k (mem_Icc.mp hk).1

theorem square_swap (n : ℕ) (F : ℕ → ℕ → ℝ) :
    square n (fun m k => F k m)=square n F := sum_comm

theorem square_add (n : ℕ) (F G : ℕ → ℕ → ℝ) :
    square n (fun m k => F m k + G m k) = square n F + square n G := by
  simp only [square,sum_add_distrib]

theorem square_sub (n : ℕ) (F G : ℕ → ℕ → ℝ) :
    square n (fun m k => F m k - G m k) = square n F - square n G := by
  simp only [square,sum_sub_distrib]

theorem square_mul (n : ℕ) (c : ℝ) (F : ℕ → ℕ → ℝ) :
    square n (fun m k => c * F m k) = c * square n F := by
  simp only [square,mul_sum]

theorem border_δ (m : ℕ) :
    border δ δ m=5*δ m-oddWeight m := by
  rw [border,part_δ,←odd_eq]
  ring

theorem border_const {m : ℕ} (hm : 0<m) :
    border δ (fun _=>1) m = m*δ m+5/2-(δ m+oddWeight m)/2 := by
  cases m with
  | zero => omega
  | succ n =>
    rw [border,part_δ,part_one,jump]
    linarith only [prior_eq n]

end FC.Fibre.ATG.H.Six
#print axioms FC.Fibre.ATG.H.Six.max_square
#print axioms FC.Fibre.ATG.H.Six.max_parts
#print axioms FC.Fibre.ATG.H.Six.border_const
