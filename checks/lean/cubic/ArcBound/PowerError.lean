import Terms
import Supremum

namespace SFC3.ArcBound

variable {n : ℕ} {x y z w D M ε : ℝ}

theorem pow_error (hx : |x| ≤ M) (hy : |y| ≤ M) (he : |x-y| ≤ ε) (k : ℕ) :
    |x^k - y^k| ≤ k*M^(k-1)*ε := by
  have hm := (abs_nonneg _).trans hx
  have hp := (abs_nonneg _).trans he
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1)-y^(k+1) = x*(x^k-y^k)+y^k*(x-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    have h := add_le_add (mul_le_mul hx ih (abs_nonneg _) hm)
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy k) he (abs_nonneg _) (by positivity))
    refine h.trans_eq ?_
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
      ring

def Term.weight (h : Term n) (D M : ℤ) :=
  (h.k:ℤ)*|h.c| * M^(h.k-1)*D^(n-h.k)

def weight (F : Form n) (D M : ℤ) := (F.map (fun h => h.weight D M)).sum
def mass (F : Form n) := (F.map (fun h => (h.k:ℤ)*|h.c|)).sum

variable {d m : ℤ}

theorem Term.error (a : Term n) (hx : |x| ≤ (d:ℝ)) (hy : |y| ≤ (d:ℝ))
    (hz : |z| ≤ (m:ℝ)) (hw : |w| ≤ (m:ℝ)) (he : |z-w| ≤ ε) :
    |a.atXYZ x y z-a.atXYZ x y w| ≤ (a.weight d m:ℝ)*ε := by
  have hd := (abs_nonneg _).trans hx
  unfold Term.atXYZ Term.weight
  rw [← mul_sub,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow]
  have h := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx a.i)
      (abs_nonneg (a.c:ℝ))) (pow_le_pow_left₀ (abs_nonneg _) hy a.j)
      (by positivity) (by positivity)) (pow_error hz hw he a.k) (abs_nonneg _) (by positivity)
  refine h.trans_eq ?_
  have hk : n-a.k = a.i+a.j := by have := a.deg; omega
  rw [hk,pow_add]
  push_cast
  ring

theorem form_error (F : Form n) (hx : |x| ≤ (d:ℝ)) (hy : |y| ≤ (d:ℝ))
    (hz : |z| ≤ (m:ℝ)) (hw : |w| ≤ (m:ℝ)) (he : |z-w| ≤ ε) :
    |ev F x y z-ev F x y w| ≤ (weight F d m:ℝ)*ε := by
  induction F with
  | nil => simp [ev,weight]
  | cons a F ih =>
    rw [ev_cons,ev_cons,add_sub_add_comm,
      show weight (a :: F) d m = a.weight d m + weight F d m by simp [weight],
      Int.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (a.error hx hy hz hw he) ih)

theorem weight_diag (F : Form n) (M : ℤ) : weight F M M = mass F * M^(n-1) := by
  induction F with
  | nil => simp [weight,mass]
  | cons a F ih =>
    rw [show weight (a :: F) M M = a.weight M M + weight F M M by simp [weight],
      show mass (a :: F) = (a.k:ℤ)*|a.c| + mass F by simp [mass],ih,add_mul]
    congr 1
    unfold Term.weight
    by_cases hk : a.k = 0
    · simp [hk]
    · rw [mul_assoc _ (M^_) (M^_),← pow_add,
        show a.k-1+(n-a.k) = n-1 by have := a.deg; omega]

end SFC3.ArcBound
