import FifthEnergy
import FifthLog

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace SFC5
variable {s t : ℤ} {v : Coeff}

/-- The only two unit representatives after the ordinary quintic descent. -/
def equation (j : Bool) (v : Coeff) : Coeff :=
  if j then v.square.timesU else v.square

def proj (j : Bool) (v : Coeff) : ℤ × ℤ :=
  if j then (v.e,v.g) else (v.b,v.d-v.e)

def box (j : Bool) (x y : ℤ) : Prop :=
  if j then |x| < 133000 ∧ |y| < 116000 else |x| < 97000 ∧ |y| < 112000

theorem invU {w : Coeff} (h : w.timesU = line s t) :
    w = ⟨-s+2*t,-2*t,s+2*t,-s-t,s⟩ := by
  rcases w with ⟨a,b,d,e,g⟩
  simp only [Coeff.timesU,line,Coeff.mk.injEq] at h ⊢
  omega

theorem bounds_sq (h : |s^5| < 2^165) (ht : |8*t^5| < 2^165) :
    s^2 ≤ (2^33)^2 ∧ 9*t^2 ≤ 4*(2^33)^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (cap33 h).le 2
  rw [sq_abs] at hs
  refine ⟨hs,?_⟩
  have hu : 3 * |t| ≤ 2*2^33 := by
    by_contra! hc
    have hp := pow_le_pow_left₀ (show (0:ℤ) ≤ 2*2^33 by norm_num) hc.le 5
    rw [abs_mul,abs_pow,abs_of_pos (show (0:ℤ)<8 by norm_num)] at ht
    linarith only [ht,hp]
  have hh := pow_le_pow_left₀ (show (0:ℤ) ≤ 3 * |t| by positivity) hu 2
  rw [mul_pow,sq_abs] at hh
  linarith only [hh]

theorem plain_low (h : |s^5| < 2^165) (ht : |8*t^5| < 2^165)
    (he : v.square = line s t) : low v ≤ 86*2^33 := by
  obtain ⟨hs,hu⟩ := bounds_sq h ht
  have hh := energy v
  rw [he] at hh
  simp only [high,line] at hh
  have hb : low v ^ 2 ≤ (86*2^33)^2 := by linarith only [hh,hs,hu]
  exact (sq_le_sq₀ (by unfold low;positivity) (by positivity)).mp hb

theorem unit_low (h : |s^5| < 2^165) (ht : |8*t^5| < 2^165)
    (he : v.square.timesU = line s t) : low v ≤ 279*2^33 := by
  obtain ⟨hs,hu⟩ := bounds_sq h ht
  have hh := energy v
  rw [invU he] at hh
  simp only [high] at hh
  have hb : low v ^ 2 ≤ (279*2^33)^2 := by
    linarith only [hh,hs,hu,sq_nonneg (2*s-3*t)]
  exact (sq_le_sq₀ (by unfold low;positivity) (by positivity)).mp hb

theorem plain_box (h : low v ≤ 86*2^33) : |v.b| < 97000 ∧ |v.d-v.e| < 112000 := by
  unfold low at h
  have h₁ := sq_nonneg v.a
  have h₂ := sq_nonneg v.b
  have h₃ := sq_nonneg v.d
  have h₄ := sq_nonneg v.e
  have h₅ := sq_nonneg v.g
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    linarith only [h,h₁,h₃,h₄,h₅]
  · apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    linarith only [h,h₁,h₂,h₅,sq_nonneg (104*v.d+137*v.e)]

theorem unit_box (h : low v ≤ 279*2^33) : |v.e| < 133000 ∧ |v.g| < 116000 := by
  unfold low at h
  constructor <;> apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp <;> rw [sq_abs] <;>
    linarith only [h,sq_nonneg v.a,sq_nonneg v.b,sq_nonneg v.d,sq_nonneg v.e,sq_nonneg v.g]

theorem projection_bound {j : Bool} (hs : s ≠ 0) (hc : Compare (s^5) (8*t^5))
    (he : equation j v = line s t) : box j (proj j v).1 (proj j v).2 := by
  obtain ⟨hp,hq,_⟩ := sizes (R:=8*t^5) (pow_ne_zero 5 hs)
  have hcap := integral165 (hp.trans_le hq) (height114 (pow_ne_zero _ hs) hc)
  have hh := max_lt_iff.mp (hq.trans_lt hcap)
  cases j
  · exact plain_box (plain_low hh.1 hh.2 he)
  · exact unit_box (unit_low hh.1 hh.2 he)

end SFC5
#print axioms SFC5.projection_bound
