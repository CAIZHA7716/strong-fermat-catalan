import Normal
import Right
import Mathlib.Analysis.Real.Sqrt

namespace SFC3.Count
open Signs

def disc {R : Type*} [CommRing R] (j : Coeff R) :=
  (j.b*j.c)^2 - 4*j.a*j.c^3 - 4*j.b^3*j.d + 18*j.a*j.b*j.c*j.d - 27*(j.a*j.d)^2

def count {R : Type*} [CommRing R] [LT R] [DecidableEq R] [DecidableLT R] (j : Coeff R) : ℕ :=
  (if 0 < disc j then 3 else 1) - (if j.a = 0 then 1 else 0)

variable {a b c u : ℝ} {j : Coeff ℝ}

theorem quad_positive (ha : a ≠ 0) (hd : b^2-4*a*c < 0) (x : ℝ) :
    0 < (a*x^2+b*x+c)/a := by
  rw [show (a*x^2+b*x+c)/a = (a*(a*x^2+b*x+c))/a^2 by field_simp]
  apply div_pos _ (sq_pos_of_ne_zero ha)
  linarith only [hd,sq_nonneg (2*a*x+b)]

theorem quad_split (ha : a ≠ 0) (hd : 0 < b^2-4*a*c) :
    ∃ α β : ℝ, α < β ∧ ∀ x : ℝ, a*x^2+b*x+c = a*(x-α)*(x-β) := by
  let s := Real.sqrt (b^2-4*a*c)
  have hs : s^2 = b^2-4*a*c := Real.sq_sqrt hd.le
  have hp : 0 < s := Real.sqrt_pos.mpr hd
  let r := (-b-s)/(2*a)
  let t := (-b+s)/(2*a)
  have ne : r ≠ t := by
    intro e
    have he := (div_left_inj₀ (show 2*a ≠ 0 by positivity)).mp e
    linarith only [he,hp]
  have eq (x : ℝ) : a*x^2+b*x+c = a*(x-r)*(x-t) := by
    unfold r t
    field_simp
    linear_combination hs
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨r,t,h,eq⟩
  · exact ⟨t,r,h,fun x => by rw [eq]; ring⟩

/-- Reduce the monic equation by translation to the previously verified IVT lemma. -/
theorem monic_root (b c d : ℝ) : ∃ x : ℝ, x^3+b*x^2+c*x+d = 0 := by
  obtain ⟨t,he⟩ := Normal.root_exists (b*c/6-b^3/27-d/2) (c/3-b^2/9)
  exact ⟨t-b/3,by linear_combination he⟩

theorem cubic_root (ha : j.a ≠ 0) : ∃ u : ℝ, eval j u = 0 := by
  obtain ⟨u,hu⟩ := monic_root (j.b/j.a) (j.c/j.a) (j.d/j.a)
  refine ⟨u,?_⟩
  unfold eval
  field_simp at hu
  linear_combination hu

theorem divide (hu : eval j u = 0) :
    ∃ v w : ℝ, (∀ x : ℝ, eval j x = (x-u)*(j.a*x^2+v*x+w)) ∧
      disc j = (j.a*u^2+v*u+w)^2*(v^2-4*j.a*w) := by
  let v := j.b+j.a*u
  let w := j.c+v*u
  have hd : j.d = -w*u := by
    unfold w v
    unfold eval at hu
    linear_combination hu
  refine ⟨v,w,?_,?_⟩
  · intro x
    unfold eval
    rw [hd]
    unfold w v
    ring
  · have he : j = ⟨j.a,v-j.a*u,w-v*u,-w*u⟩ := by
      ext <;> simp [v,w,hd]
    conv => lhs; rw [he]
    simp only [disc]
    ring

theorem quad_disc (ha : j.a = 0) :
    disc j = j.b^2*(j.c^2-4*j.b*j.d) := by
  unfold disc
  rw [ha]
  ring

end SFC3.Count
