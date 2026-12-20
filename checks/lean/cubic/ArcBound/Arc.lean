import CubicCheck
import Residual
import ExactEval

namespace SFC3.ArcBound

variable {F : Form 4} {G : Form 3} {c w U D b r x y q u v Q T S E : ℤ}
  {t X Y a z W : ℝ} {L V R : List ℤ}

/-- The direct implication behind the strict integer comparison in real. -/
theorem scaled_zero (hs : 0 < S) (hq : 0 < q) (hq' : q ≤ Q)
    (hu : |u| ≤ q) (hv : |v| ≤ q) (ht : |t| ≤ 1)
    (hx : (q:ℝ)*a = (S:ℝ)*u) (hy : (q:ℝ)*z = (S:ℝ)*v)
    (he : |z-W| ≤ (U:ℝ)*E) (hl : val t L = cleared G (S:ℝ) (S:ℝ) a W)
    (check : Test G S U E Q T L) (dvd : T ∣ (ev G q u v:ℤ)) : (ev G q u v:ℤ) = 0 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hsp : (0:ℝ) < S := by exact_mod_cast hs
  have coord (j : ℤ) (b : ℝ) (h : (q:ℝ)*b = (S:ℝ)*j) (hj : |j| ≤ q) : |b| ≤ (S:ℝ) := by
    apply le_of_mul_le_mul_left _ hp
    have heq := congrArg abs h
    rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hsp] at heq
    rw [heq,mul_comm (q:ℝ) (S:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hsp.le
  have hc := scaled_error hs ht (coord u a hx hu) (coord v z hy hv) he hl
  exact dvd_zero_of_small dvd (small_value hs hq hq' hx hy hc check)

/-- Two linear chart equations and the affine parameter for this interval. -/
structure Chart (w U b r x y q u v : ℤ) (t X Y : ℝ) : Prop where
  width : 0 < w
  scale : 0 < U
  radius : 0 < r
  inside : |b| + r ≤ U
  parameter : |t| ≤ 1
  vertical : |Y| ≤ 1
  interval : (U:ℝ)*X = b + r*t
  horizontal_eq : (q:ℝ)*(x+X) = (w:ℝ)*u
  vertical_eq : (q:ℝ)*(y+Y) = (w:ℝ)*v

theorem Chart.horizontal (h : Chart w U b r x y q u v t X Y) : |X| ≤ 1 := by
  have hu : (0:ℝ) < U := by exact_mod_cast h.scale
  have hr : (0:ℝ) < r := by exact_mod_cast h.radius
  apply le_of_mul_le_mul_left _ hu
  rw [mul_one,← abs_of_pos hu,← abs_mul,h.interval,abs_of_pos hu]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hr]
  exact (add_le_add le_rfl (mul_le_of_le_one_right hr.le h.parameter)).trans
    (by exact_mod_cast h.inside)

/-- The version with the separate graph-error premise. S = w D U. -/
theorem real_zero (h : Chart w U b r x y q u v t X Y) (hd : 0 < D)
    (hq : 0 < q) (hq' : q ≤ Q) (hu : |u| ≤ q) (hv : |v| ≤ q)
    (err : |(D:ℝ)*Y - val t V| ≤ (E:ℝ))
    (out : Eval2 G (w*D*U) (w*D*U) (D*(x*U+b)) (D*r) (graph U y D V) L)
    (check : Test G (w*D*U) U E Q T L)
    (dvd : T ∣ (ev G q u v:ℤ)) : (ev G q u v:ℤ) = 0 := by
  have hh := out.spec t
  rw [graph_spec] at hh
  have hU : (0:ℝ) < U := by exact_mod_cast h.scale
  refine scaled_zero (mul_pos (mul_pos h.width hd) h.scale) hq hq' hu hv h.parameter
    (z := (U:ℝ)*((y:ℝ)*D+D*Y)) ?_ ?_ ?_ hh check dvd
  · push_cast
    linear_combination (D:ℝ)*U*h.horizontal_eq - (D:ℝ)*q*h.interval
  · push_cast
    linear_combination (U:ℝ)*D*h.vertical_eq
  · rw [← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos hU]
    exact mul_le_mul_of_nonneg_left err hU.le

/-- No root error, real supremum or floating point estimate is an input.
    The two Eval2 conditions and the strict comparison are integer checks. -/
theorem arc_zero (h : Chart w U b r x y q u v t X Y) (hd : 0 < D)
    (hq : 0 < q) (hq' : q ≤ Q) (hu : |u| ≤ q) (hv : |v| ≤ q)
    (root : ev (quartic c F) 1 X Y = 0)
    (hm : 0 < margin F c D V)
    (res : Eval2 (quartic c F) U D b r (poly V) R)
    (out : Eval2 G (w*D*U) (w*D*U) (D*(x*U+b)) (D*r) (graph U y D V) L)
    (check : Test G (w*D*U) U (residual F c D U V R) Q T L)
    (dvd : T ∣ (ev G q u v:ℤ)) : (ev G q u v:ℤ) = 0 := by
  have hr := res.spec t
  rw [realize_poly,← h.interval] at hr
  exact real_zero h hd hq hq' hu hv
    (residual_spec hd h.scale h.parameter h.horizontal h.vertical root hm hr) out check dvd

end SFC3.ArcBound
