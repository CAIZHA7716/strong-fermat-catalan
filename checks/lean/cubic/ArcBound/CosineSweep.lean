import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SFC3.ArcBound

def norm : List ℤ → ℤ
  | [] => 0
  | a :: l => |a| + norm l

theorem norm_nonneg (l : List ℤ) : 0 ≤ norm l := by
  induction l with
  | nil => exact le_refl _
  | cons a l ih => exact add_nonneg (abs_nonneg _) ih

/-- Add to a slot with implicit zero padding. -/
def put : ℕ → ℤ → List ℤ → List ℤ
  | 0, a, [] => [a]
  | 0, a, x :: xs => (a+x) :: xs
  | n+1, a, [] => 0 :: put n a []
  | n+1, a, x :: xs => x :: put n a xs

def lower : ℕ → ℕ
  | 0 => 1
  | n+1 => n

/-- At index zero both updates go to slot one. -/
def sweep (i : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: l => put (i+1) a (put (lower i) a (sweep (i+1) l))

noncomputable def basis (θ : ℝ) (i : ℕ) := Real.cos (i*θ)

noncomputable def series (θ : ℝ) (i : ℕ) : List ℤ → ℝ
  | [] => 0
  | a :: l => a*basis θ i + series θ (i+1) l

theorem basis_step (θ : ℝ) (i : ℕ) :
    basis θ (i+1) + basis θ (lower i) = 2*Real.cos θ*basis θ i := by
  cases i with
  | zero => simp [basis,lower]; ring
  | succ n =>
    have h₁ : ((↑(n+1+1):ℝ)*θ) = (↑(n+1):ℝ)*θ + θ := by push_cast; ring
    have h₂ : (n:ℝ)*θ = (↑(n+1):ℝ)*θ - θ := by push_cast; ring
    rw [basis,basis,basis,lower,h₁,h₂,Real.cos_add,Real.cos_sub]
    ring

theorem series_put (θ : ℝ) (i n : ℕ) (a : ℤ) (l : List ℤ) :
    series θ i (put n a l) = a*basis θ (i+n) + series θ i l := by
  induction n generalizing i l with
  | zero => cases l <;> simp [series,put,add_mul,add_assoc]
  | succ n ih =>
    cases l <;> simp [series,put,ih,show i+1+n = i+(n+1) by omega]; ring

theorem series_sweep (θ : ℝ) (i : ℕ) (l : List ℤ) :
    series θ 0 (sweep i l) = 2*Real.cos θ*series θ i l := by
  induction l generalizing i with
  | nil => simp [series,sweep]
  | cons a l ih =>
    rw [sweep,series_put,series_put,zero_add,zero_add,ih,series]
    linear_combination (a:ℝ)*basis_step θ i

theorem series_bound (θ : ℝ) (i : ℕ) (l : List ℤ) : |series θ i l| ≤ (norm l:ℝ) := by
  induction l generalizing i with
  | nil => simp [series,norm]
  | cons a l ih =>
    rw [series,norm,Int.cast_add,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

end SFC3.ArcBound
