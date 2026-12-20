import Terms
import Supremum
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace SFC3.ArcBound
open Polynomial

noncomputable section

def poly : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + Polynomial.X*poly l

def realize (t : ℝ) := eval₂RingHom (Int.castRingHom ℝ) t

theorem realize_C (t : ℝ) (a : ℤ) : realize t (C a) = (a:ℝ) := by
  simp [realize]

theorem realize_X (t : ℝ) : realize t Polynomial.X = t := by
  simp [realize]

theorem realize_poly (t : ℝ) (l : List ℤ) : realize t (poly l) = val t l := by
  induction l with
  | nil => simp [val,poly]
  | cons a l ih => rw [poly,map_add,map_mul,realize_C,realize_X,ih,val]

theorem cleared_map {n : ℕ} (F : Form n) (t : ℝ) (U D a W : ℤ[X]) :
    realize t (cleared F U D a W) =
    cleared F (realize t U) (realize t D) (realize t a) (realize t W) := by
  induction F with
  | nil => simp [cleared]
  | cons h F ih =>
    simp only [cleared,List.map_cons,List.sum_cons,map_add,map_mul,map_intCast,map_pow] at ih ⊢
    rw [ih]

/-- A polynomial equality over the integers, allowing trailing zeros. -/
def Eval2 {n : ℕ} (F : Form n) (U D a b : ℤ) (Z : ℤ[X]) (L : List ℤ) : Prop :=
  poly L = cleared F (C U) (C D) (C a+C b*Polynomial.X) Z

theorem Eval2.spec {n : ℕ} {F : Form n} {U D a b : ℤ} {Z : ℤ[X]} {L : List ℤ}
    (h : Eval2 F U D a b Z L) (t : ℝ) :
    val t L = cleared F (U:ℝ) (D:ℝ) ((a:ℝ)+b*t) (realize t Z) := by
  rw [← realize_poly,h,cleared_map,map_add,map_mul,realize_X,realize_C,realize_C,
    realize_C,realize_C]

def graph (U y D : ℤ) (V : List ℤ) := C U * (C (y*D) + poly V)

theorem graph_spec (U y D : ℤ) (V : List ℤ) (t : ℝ) :
    realize t (graph U y D V) = (U:ℝ)*((y:ℝ)*D + val t V) := by
  rw [graph,map_mul,map_add,realize_C,realize_C,realize_poly,Int.cast_mul]

end
end SFC3.ArcBound
