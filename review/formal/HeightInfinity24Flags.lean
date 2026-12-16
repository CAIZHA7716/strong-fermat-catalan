import HeightInfinity24SL
import FlagBase
import TestMark

/-! Integral coordinates for all six flags. Both chart directions use
the same polynomial k²+k+1 controlling the archimedean length. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.Infinity24
open Real Jet

def alpha (vertical : Bool) (k : ℤ) : ℤ × ℤ :=
  if vertical then (k,1) else (1,k)

def beta (vertical : Bool) : ℤ × ℤ :=
  if vertical then (-1,0) else (0,-1)

def side (l : Bool) : Test.Direction := if l then .long else .short

theorem basis_det (r : Bool) (k : ℤ) :
    (alpha r k).1*(beta r).2-(alpha r k).2*(beta r).1 = if r then 1 else -1 := by
  cases r <;> simp [alpha,beta]

theorem int_sq (k : ℤ) : ‖(k:ℂ)‖^2=(k:ℝ)^2 := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem alpha_sq (r : Bool) (k : ℤ) :
    rowSq ((alpha r k).1:ℂ) ((alpha r k).2:ℂ) = 2*((k:ℝ)^2+k+1)/sqrt 3 := by
  rw [rowSq,← Int.cast_add,int_sq,int_sq,int_sq,Int.cast_add]
  cases r <;> simp [alpha] <;> ring

theorem flag_cost (l : Bool) :
    log ((2*(if l then 3 else 1))/sqrt 3)/2 = Test.cost (side l) := by
  cases l
  · simp only [Bool.false_eq_true,ite_false,mul_one,side,Test.cost]
    rw [log_div (by positivity) (by positivity),log_sqrt (by norm_num)]
    ring
  · simp only [ite_true,side,Test.cost]
    rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by norm_num),
      log_sqrt (by norm_num)]
    ring

theorem flag_pos (l : Bool) : 0 < Test.cost (side l) := by
  have h₃ : sqrt 3 < 2 := by
    nlinarith only [sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  rw [← flag_cost]
  apply div_pos (log_pos _) (by norm_num)
  apply (one_lt_div (by positivity)).mpr
  cases l <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith only [h₃]

theorem alpha_cost (r l : Bool) {k : ℤ} (hk : k^2+k+1 = if l then 3 else 1) :
    log ‖applied ((alpha r k).1:ℂ) ((alpha r k).2:ℂ)‖ = Test.cost (side l) := by
  have h : (k:ℝ)^2+k+1 = if l then 3 else 1 := by
    cases l <;> simp at hk ⊢ <;> exact_mod_cast hk
  rw [log_applied,alpha_sq,h,flag_cost]

variable {K : Type} [Field K] {v : Val K} {q : ℕ} {A B z x y : K}

theorem alpha_min (h : Normal v q) (r : Bool) (k : ℤ) :
    min (v ((alpha r k).1:K)) (v ((alpha r k).2:K)) = 0 := by
  have hk : Ge v (k:K) 0 := by
    by_cases hk : k=0
    · rw [hk,Int.cast_zero]; exact Ge.zero _ _
    exact (signed_val h hk).ge.down (by positivity)
  have h₁ : v 1=0 := by simpa only [Eqv,WithTop.coe_zero] using val_one v
  have h₀ : 0 ≤ v (k:K) := by simpa only [Ge,WithTop.coe_zero] using hk
  cases r <;> simp [alpha,h₁,h₀]

def represents (A B y : K) (r : Bool) (k : ℤ) :=
  ∃ c : K, c≠0 ∧ A=c*((alpha r k).1+y*(beta r).1) ∧ B=c*((alpha r k).2+y*(beta r).2)

theorem fromX {k : ℤ} (h : XDir A B (k:K) y) : represents A B y false k := by
  refine ⟨A,h.1,?_,?_⟩
  · simp [alpha,beta]
  · simp [alpha,beta]
    linear_combination h.2

theorem fromY {k : ℤ} (h : YDir A B (k:K) y) : represents A B y true k := by
  refine ⟨B,h.1,?_,?_⟩
  · simp [alpha,beta]
    linear_combination h.2
  · simp [alpha,beta]

theorem flag_integral {l : Bool} (h : Jet.Flag z x l y) :
    ∃ (r : Bool) (k : ℤ), (k^2+k+1 = if l then 3 else 1) ∧
      represents (1-x) (z-z^2*x) y r k := by
  cases l
  · rcases h with h|h|h
    · exact ⟨true,0,by decide,fromY (by simpa using h)⟩
    · exact ⟨false,-1,by decide,fromX (by simpa using h)⟩
    · exact ⟨false,0,by decide,fromX (by simpa using h)⟩
  · rcases h with h|h|h
    · exact ⟨true,-2,by decide,fromY (by simpa using h)⟩
    · exact ⟨false,1,by decide,fromX (by simpa using h)⟩
    · exact ⟨false,-2,by decide,fromX (by simpa using h)⟩

end FC.Fibre.Infinity24
#print axioms FC.Fibre.Infinity24.basis_det
#print axioms FC.Fibre.Infinity24.alpha_min
#print axioms FC.Fibre.Infinity24.alpha_cost
#print axioms FC.Fibre.Infinity24.flag_integral
