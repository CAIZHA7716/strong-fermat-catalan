import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SFC3.UnitCase

@[ext] structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Triple

def prod (x y : Triple) : Triple :=
  ⟨x.a*y.a+2*(x.b*y.c+x.c*y.b),
   x.a*y.b+x.b*y.a+2*x.c*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a⟩

instance : CommMonoid Triple where
  one := ⟨1,0,0⟩
  mul := prod
  one_mul x := by change prod ⟨1,0,0⟩ x = x; simp [prod]
  mul_one x := by change prod x ⟨1,0,0⟩ = x; simp [prod]
  mul_assoc x y z := by
    change prod (prod x y) z = prod x (prod y z)
    ext <;> simp only [prod] <;> ring
  mul_comm x y := by
    change prod x y = prod y x
    ext <;> simp only [prod] <;> ring

theorem mul_def (x y : Triple) : x*y = prod x y := rfl
theorem one_def : (1 : Triple) = ⟨1,0,0⟩ := rfl

def u : Triple := ⟨-1,1,0⟩
def v : Triple := ⟨1,1,1⟩

theorem uv : u*v = 1 := by
  rw [mul_def,one_def]
  norm_num [prod,u,v]

theorem cancel (n : ℕ) : u^n*v^n = 1 := by rw [← mul_pow,uv,one_pow]

def norm (z : Triple) := z.a^3+2*z.b^3+4*z.c^3-6*z.a*z.b*z.c

theorem norm_mul_u (z : Triple) : (z*u).norm = z.norm := by
  simp only [mul_def,u,prod,norm]
  ring

theorem norm_mul_v (z : Triple) : (z*v).norm = z.norm := by
  simp only [mul_def,v,prod,norm]
  ring

theorem norm_pow_u (z : Triple) (n : ℕ) : (z*u^n).norm = z.norm := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← mul_assoc,norm_mul_u,ih]

theorem norm_pow_v (z : Triple) (n : ℕ) : (z*v^n).norm = z.norm := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← mul_assoc,norm_mul_v,ih]

noncomputable section
def val (r : ℝ) (z : Triple) : ℝ := z.a + z.b*r + z.c*r^2

structure Root (r : ℝ) : Prop where
  cube : r^3 = 2
  low : 1 < r
  high : r < 63/50

theorem root_exists : ∃ r, Root r := by
  obtain ⟨r,hr,hc⟩ := intermediate_value_Icc (a := (1:ℝ)) (b := 63/50)
    (by norm_num) (show Continuous (fun x : ℝ => x^3) by fun_prop).continuousOn
    (show (2:ℝ) ∈ Set.Icc ((1:ℝ)^3) ((63/50:ℝ)^3) by norm_num)
  change r^3 = 2 at hc
  refine ⟨r,hc,hr.1.lt_of_ne ?_,hr.2.lt_of_ne ?_⟩
  · intro e; rw [← e] at hc; norm_num at hc
  · intro e; rw [e] at hc; norm_num at hc

variable {r : ℝ}

theorem val_mul (h : Root r) (x y : Triple) : val r (x*y) = val r x * val r y := by
  simp only [val,mul_def,prod]
  push_cast
  linear_combination -((x.b:ℝ)*y.c+x.c*y.b+x.c*y.c*r)*h.cube

theorem val_one (r : ℝ) : val r 1 = 1 := by simp [val,one_def]

theorem val_pow (h : Root r) (x : Triple) (n : ℕ) : val r (x^n) = val r x ^ n := by
  induction n with
  | zero => simp [val_one]
  | succ n ih => rw [pow_succ,val_mul h,ih,pow_succ]

theorem val_v (h : Root r) : 1 < val r v ∧ val r v < 4 := by
  simp only [v,val,Int.cast_one,one_mul]
  have hr := h.low
  have hs := pow_le_pow_left₀ (show 0 ≤ r by linarith) h.high.le 2
  constructor <;> linarith [h.high,sq_nonneg r]

theorem val_u_pos (h : Root r) : 0 < val r u := by
  simp [val,u]
  linarith [h.low]

def cof (x y z : ℝ) := x^2+y^2+z^2-x*y-y*z-z*x

theorem norm_formula (h : Root r) (z : Triple) :
    val r z * cof z.a (z.b*r) (z.c*r^2) = (z.norm:ℝ) := by
  unfold val cof norm
  push_cast
  linear_combination ((z.b:ℝ)^3 + (z.c:ℝ)^3*(r^3+2) - 3*z.a*z.b*z.c)*h.cube

end
end Triple
end SFC3.UnitCase
