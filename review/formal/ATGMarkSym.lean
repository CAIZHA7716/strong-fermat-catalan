import ATGMarkE
import Mathlib.Algebra.BigOperators.Intervals

/-! H, the scalar identities in the symmetric-power transfer.
Weights, integral orders, the exact Dynkin index, binomial terms
of the Gram--Schmidt lengths and both choices of matching. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.H.Sym
open Finset

def rank (n : ℕ) : ℝ := (n:ℝ)+1
def J (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)/6
def center (n i : ℕ) := (i:ℝ)-(n:ℝ)/2
def order (n : ℕ) (a t : ℝ) (i : ℕ) := (n:ℝ)*t+a*center n i
def length (n : ℕ) (h : ℝ) (i : ℕ) :=
  2*center n i*h-Real.log (Nat.choose n i)/2
def G (n : ℕ) := -(∑ i∈range (n+1),Real.log (Nat.choose n i))/2

theorem J_pos {n : ℕ} (hn : 0<n) : 0<J n := by unfold J;positivity

theorem scale {n : ℕ} (hn : 0<n) :
    rank n*n^2/J n=6*(n:ℝ)/(n+2) ∧ rank n*n^2/J n<6 := by
  have he : rank n*n^2/J n=6*(n:ℝ)/(n+2) := by
    unfold rank J
    field_simp
  rw [he]
  constructor
  · rfl
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem integral_order {a t n : ℕ} (hn : Even n) (ht : a≤2*t) (i : ℕ) :
    order n a t i = ((n*t-(n/2)*a+a*i:ℕ):ℝ) := by
  obtain ⟨m,rfl⟩ := hn
  rw [show (m+m)/2=m by omega]
  have h : m*a ≤ (m+m)*t := by
    nlinarith [(Nat.mul_le_mul_left m ht)]
  rw [Nat.cast_add,Nat.cast_sub h]
  simp only [order,center,Nat.cast_add,Nat.cast_mul]
  ring

theorem moment (n : ℕ) :
    (∑ i∈range (n+1),(i:ℝ))=(n:ℝ)*(n+1)/2 ∧
    (∑ i∈range (n+1),(i:ℝ)^2)=(n:ℝ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (f:=fun i : ℕ => (i:ℝ)^2),ih.1,ih.2,Nat.cast_succ]
    constructor <;> ring

theorem sum_center (n : ℕ) : (∑ i∈range (n+1),center n i)=0 := by
  rw [show (∑ i∈range (n+1),center n i) =
      ∑ i∈range (n+1), ((i:ℝ)-(n:ℝ)/2) from rfl,
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,(moment n).1]
  ring

theorem sum_square (n : ℕ) : (∑ i∈range (n+1),(center n i)^2)=J n/2 := by
  simp_rw [center,sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,(moment n).1,(moment n).2,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,J]
  ring

theorem center_flip {i n : ℕ} (hi : i≤n) : center n (n-i)= -center n i := by
  rw [center,Nat.cast_sub hi,center]
  ring

theorem choose_cancel (n : ℕ) :
    (∑ i∈range (n+1),center n i*Real.log (Nat.choose n i))=0 := by
  let f := fun i => center n i * Real.log (Nat.choose n i)
  have h : (∑ i∈range (n+1),f (n-i))=∑ i∈range (n+1),f i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect f (n+1)
  have he : (∑ i∈range (n+1),f (n-i))=∑ i∈range (n+1), -f i := by
    apply sum_congr rfl
    intro i hi
    have hin := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [f,center_flip hin,Nat.choose_symm hin,neg_mul]
  rw [he,sum_neg_distrib] at h
  exact neg_eq_self.mp h

theorem total (n : ℕ) (a t : ℝ) : (∑ i∈range (n+1),order n a t i)=rank n*n*t := by
  simp only [order,sum_add_distrib,←mul_sum,sum_center,mul_zero,add_zero,sum_const,
    card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,rank]
  ring

theorem centered (n : ℕ) (a t : ℝ) :
    (∑ i∈range (n+1),order n a t i*center n i)=J n*a/2 := by
  simp only [order,add_mul,mul_assoc a,←pow_two,sum_add_distrib,←mul_sum,sum_center,
    sum_square]
  ring

theorem product (n : ℕ) (a t b u : ℝ) :
    (∑ i∈range (n+1),order n a t i*order n b u i) =
      rank n*n^2*t*u+J n*a*b/2 := by
  simp_rw [show ∀ i,order n a t i*order n b u i=
      order n a t i*(n*u)+order n a t i*center n i*b by
        intro i; unfold order;ring]
  rw [sum_add_distrib,←sum_mul,←sum_mul,total,centered]
  ring

theorem reversed (n : ℕ) (a t b u : ℝ) :
    (∑ i∈range (n+1),order n a t i*order n b u (n-i)) =
      rank n*n^2*t*u-J n*a*b/2 := by
  have h (i : ℕ) (hi : i∈range (n+1)) : order n b u (n-i)=order n (-b) u i := by
    rw [order,center_flip (Nat.le_of_lt_succ (mem_range.mp hi)),order,mul_neg,neg_mul]
  rw [sum_congr rfl (fun i hi => congrArg (order n a t i * ·) (h i hi)),product]
  ring

theorem heights (n : ℕ) (a t h : ℝ) :
    (∑ i∈range (n+1),order n a t i*length n h i) =
      J n*a*h+n*t*G n := by
  have he (i) : order n a t i*length n h i =
      order n a t i*center n i*(2*h) - (n*t)*Real.log (Nat.choose n i)/2 -
        a*(center n i*Real.log (Nat.choose n i))/2 := by
    unfold order length
    ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_div,←sum_div,←mul_sum,←mul_sum,
    choose_cancel,centered,G]
  ring

theorem flags (n : ℕ) (w h : ℝ) :
    (∑ i∈range (n+1),w*center n i*length n h i) = J n*w*h := by
  simpa only [order,mul_zero,zero_add,zero_mul,add_zero] using heights n w 0 h

end FC.Fibre.ATG.H.Sym
#print axioms FC.Fibre.ATG.H.Sym.heights
#print axioms FC.Fibre.ATG.H.Sym.flags
#print axioms FC.Fibre.ATG.H.Sym.reversed
