import ATGMarkMoment

/-! The scalar contact pairing is symmetric after discounting. Bumping one order has an exact linear cost and no self contact. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Finset

variable {I : Type} [DecidableEq I]

structure Contact (I : Type) where
  d : I → ℝ
  c : I → I → ℝ
  self : ∀ i,c i i=0
  pair : ∀ i j,d i*c i j=d j*c j i

def bump (a : I → ℕ) (s i : I) := a i+if i=s then 1 else 0
def addAt (f : I → ℝ) (s : I) (x : ℝ) (i : I) := f i+if i=s then x else 0
def castOrd (a : I → ℕ) (i : I) := (a i:ℝ)
def mean (n : ℕ) (a m : I → ℕ) (i : I) := (n:ℝ)/2*castOrd a i+castOrd m i

theorem cast_bump (a : I → ℕ) (s : I) : castOrd (bump a s) = addAt (castOrd a) s 1 := by
  funext i
  simp only [castOrd,bump,addAt,Nat.cast_add]
  split <;> simp

theorem mean_bump (n : ℕ) (a m : I → ℕ) (s : I) :
    mean n (bump a s) m = addAt (mean n a m) s (n/2) := by
  funext i
  simp only [mean,cast_bump,addAt]
  split <;> ring

theorem mean_raise (n : ℕ) (a m : I → ℕ) (s : I) :
    mean n a (bump m s) = addAt (mean n a m) s 1 := by
  funext i
  simp only [mean,cast_bump,addAt,add_assoc]

namespace Contact
variable [Fintype I] (q : Contact I)

def depth (a : I → ℝ) (i : I) := ∑ j,q.c i j*a j
def pairSum (a b : I → ℝ) := ∑ i,q.d i*a i*q.depth b i
def scalar (a : I → ℝ) := q.pairSum a a/2

theorem depth_add (a : I → ℝ) (s : I) (x : ℝ) (i : I) :
    q.depth (addAt a s x) i=q.depth a i+q.c i s*x := by
  simp [depth,addAt,mul_add,sum_add_distrib,mul_ite]

omit [DecidableEq I] in
theorem depth_mean (n : ℕ) (a m : I → ℕ) (i : I) :
    q.depth (mean n a m) i=(n:ℝ)/2*q.depth (castOrd a) i + q.depth (castOrd m) i := by
  simp only [depth,mean,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro _ _
  ring

theorem depth_bump (a : I → ℕ) (s i : I) :
    q.depth (castOrd (bump a s)) i=q.depth (castOrd a) i+q.c i s := by
  rw [cast_bump,q.depth_add,mul_one]

omit [DecidableEq I] in
theorem symm (a b : I → ℝ) : q.pairSum a b=q.pairSum b a := by
  simp only [pairSum,depth,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  linear_combination a j*b i*q.pair j i

theorem pair_add (a b : I → ℝ) (s : I) (x : ℝ) :
    q.pairSum (addAt a s x) b=q.pairSum a b+q.d s*x*q.depth b s := by
  simp [pairSum,addAt,mul_add,add_mul,sum_add_distrib,mul_ite,ite_mul]

theorem scalar_add (a : I → ℝ) (s : I) (x : ℝ) :
    q.scalar (addAt a s x) = q.scalar a + q.d s*x*q.depth a s := by
  rw [scalar,scalar,q.pair_add,q.symm a,q.pair_add,q.depth_add,q.self]
  ring

omit [DecidableEq I] in
theorem scalar_scale (a : I → ℝ) (x : ℝ) :
    q.scalar (fun i => x*a i)=x^2*q.scalar a := by
  unfold scalar pairSum depth
  rw [←mul_div_assoc]
  simp only [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [DecidableEq I] in
theorem empty : q.scalar (fun _ => 0)=0 := by simp [scalar,pairSum]

end Contact

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Contact.scalar_add
#print axioms FC.Fibre.ATG.H.Power.Contact.scalar_scale
