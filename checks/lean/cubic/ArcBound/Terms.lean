import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace SFC3.ArcBound

/-- c x^i y^j z^k, with i+j+k=n. Lists may omit zero terms. -/
structure Term (n : ℕ) where
  i : ℕ
  j : ℕ
  k : ℕ
  c : ℤ
  deg : i+j+k = n

abbrev Form (n : ℕ) := List (Term n)

variable {n : ℕ} {R : Type*} [CommRing R]

def Term.atXYZ (h : Term n) (x y z : R) := (h.c:R)*x^h.i*y^h.j*z^h.k

def ev (F : Form n) (x y z : R) := (F.map (fun h => h.atXYZ x y z)).sum

theorem ev_cons (a : Term n) (F : Form n) (x y z : R) :
    ev (a :: F) x y z = a.atXYZ x y z + ev F x y z := by simp [ev]

theorem ev_cast (F : Form n) (x y z : ℤ) :
    ev F (x:ℝ) (y:ℝ) (z:ℝ) = ((ev F x y z:ℤ):ℝ) := by
  induction F with
  | nil => simp [ev]
  | cons a F ih => rw [ev_cons,ev_cons,ih]; simp [Term.atXYZ]

theorem scale (F : Form n) (r x y z : R) :
    ev F (r*x) (r*y) (r*z) = r^n * ev F x y z := by
  induction F with
  | nil => simp [ev]
  | cons a F ih =>
    rw [ev_cons,ev_cons,ih,mul_add]
    congr 1
    unfold Term.atXYZ
    rw [mul_pow,mul_pow,mul_pow,show r^n = r^(a.i+a.j+a.k) from congrArg (r^·) a.deg.symm,pow_add,pow_add]
    ring

/-- Per-term evaluation of eval2 with numerator arguments a,W and scales U,D. -/
def cleared (F : Form n) (U D a W : R) :=
  (F.map (fun h => (h.c:R)*U^(n-h.j)*D^(n-h.k)*a^h.j*W^h.k)).sum

theorem cleared_eval (F : Form n) (U D X W : R) :
    cleared F U D (U*X) W = U^n*ev F D (D*X) W := by
  induction F with
  | nil => simp [ev,cleared]
  | cons a F ih =>
    rw [ev_cons,mul_add,← ih]
    simp only [cleared,List.map_cons,List.sum_cons]
    congr 1
    have hj : n-a.j+a.j = n := Nat.sub_add_cancel (by have := a.deg; omega)
    have hk : n-a.k = a.i+a.j := by have := a.deg; omega
    unfold Term.atXYZ
    rw [mul_pow,mul_pow,hk,pow_add,show U^n = U^(n-a.j)*U^a.j by rw [← pow_add,hj]]
    ring

theorem cleared_diag (F : Form n) {S : ℝ} (hs : 0 < S) (a W : ℝ) :
    cleared F S S a W = S^n*ev F S a W := by
  have h := cleared_eval F S S (a/S) W
  rwa [mul_div_cancel₀ _ hs.ne'] at h

end SFC3.ArcBound
