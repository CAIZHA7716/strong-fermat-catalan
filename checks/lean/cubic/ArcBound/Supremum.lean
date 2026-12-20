import CosineSweep

namespace SFC3.ArcBound

noncomputable def val (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: l => a + t*val t l

/-- Horner evaluation up to and including degree n, with zero padding. -/
noncomputable def part (t : ℝ) : ℕ → List ℤ → ℝ
  | 0, l => (l.headD 0:ℤ)
  | n+1, l => (l.headD 0:ℤ) + t*part t n l.tail

def cheb : ℕ → List ℤ → List ℤ
  | 0, l => [l.headD 0]
  | n+1, l => put 0 (l.headD 0 * 2^(n+1)) (sweep 0 (cheb n l.tail))

def bound (n : ℕ) (l : List ℤ) : ℤ := norm (cheb n l) + 2^n*norm (l.drop (n+1))
def sup12 (l : List ℤ) := norm (cheb 12 l) + 4096*norm (l.drop 13)

theorem val_bound {t : ℝ} (ht : |t| ≤ 1) (l : List ℤ) : |val t l| ≤ (norm l:ℝ) := by
  induction l with
  | nil => simp [val,norm]
  | cons a l ih =>
    rw [val,norm,Int.cast_add,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

theorem val_split (t : ℝ) (n : ℕ) (l : List ℤ) :
    val t l = part t n l + t^(n+1)*val t (l.drop (n+1)) := by
  induction n generalizing l with
  | zero => cases l <;> simp [part,val]
  | succ n ih =>
    have h₁ : val t l = (l.headD 0:ℤ) + t*val t l.tail := by cases l <;> simp [val]
    have h₂ : l.tail.drop (n+1) = l.drop (n+1+1) := by cases l <;> simp
    rw [h₁,ih,h₂,part,pow_succ t (n+1)]
    ring

theorem cheb_identity (θ : ℝ) (n : ℕ) (l : List ℤ) :
    series θ 0 (cheb n l) = 2^n*part (Real.cos θ) n l := by
  induction n generalizing l with
  | zero => simp [cheb,series,basis,part]
  | succ n ih =>
    rw [cheb,series_put,series_sweep,ih,part,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      show basis θ (0+0) = 1 by simp [basis],pow_succ]
    ring

theorem bound_spec {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) (l : List ℤ) :
    2^n*|val t l| ≤ (bound n l:ℝ) := by
  have hθ := Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2
  have h₁ := series_bound (Real.arccos t) 0 (cheb n l)
  rw [cheb_identity,hθ,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^n)] at h₁
  have h₂ : |t^(n+1)*val t (l.drop (n+1))| ≤ (norm (l.drop (n+1)):ℝ) := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans
      (val_bound ht _)
  rw [val_split t n,bound,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : (0:ℝ) ≤ 2^n)).trans ?_
  rw [mul_add]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem sup12_spec {t : ℝ} (ht : |t| ≤ 1) (l : List ℤ) :
    4096*|val t l| ≤ (sup12 l:ℝ) := by
  have h := bound_spec ht 12 l
  rw [show (2:ℝ)^12 = 4096 by norm_num] at h
  exact h

end SFC3.ArcBound
