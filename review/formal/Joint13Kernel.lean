import Joint13Base

/-! Use the same increasing slot order throughout.  On the first
lower kernel the first upper output has a common two-term form.
On the next kernel the integral part of its coefficient remains
divisible by the transported shift. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Thirteen
open Jet Fibre.ATG.Local
variable {A E : Type} [CommRing A] [Field E] {q : ℕ} {v : Val E}
    {p : Period A q v} {r : Chart p} {x : ℚ} {c : ℝ} {a b d : A}

structure Zone (r : Chart p) (x : ℚ) (c : ℝ) : Prop where
  prime : q.Prime
  val : Eqv v (q:E) 1
  left : 0≤x
  middle : (q:ℝ)*x ≤ c
  right : c≤1
  contact : Ge v r.Y c

def up (p : Period A q v) (a : A) := p.θ (p.fr 1 a)
def factor (p : Period A q v) (x : ℚ) := up p (p.shift x)*up p p.ξ

namespace Zone
variable (h : Zone r x c)

include h in
theorem x0 : 0≤(x:ℝ) := by exact_mod_cast h.left

include h in
theorem xle : (x:ℝ)≤c :=
  (le_mul_of_one_le_left h.x0 (by exact_mod_cast h.prime.one_lt.le : 1≤(q:ℝ))).trans h.middle

include h in
theorem upper_shift : Eqv v (up p (p.shift x)) ((q:ℝ)*x) := by
  rw [up,p.mapped (p.brShift x h.left),pow_one]
  exact (p.order x h.left).pow q

include h in
theorem factor_val : Eqv v (factor p x) ((q:ℝ)*x+1) :=
  h.upper_shift.mul (p.contact h.prime h.val (k:=1) le_rfl)

include h in
theorem shift_div : p.shift x ∣ r.s :=
  p.divide (p.brShift _ h.left) r.hs
    ((show v (p.θ (p.shift x))=↑(x:ℝ) from p.order x h.left).le.trans
      (h.contact.down h.xle))

include h in
theorem upper_div : p.fr 1 (p.shift x) ∣ r.s := by
  apply p.divide _ r.hs
  · exact (show v (p.θ (p.fr 1 (p.shift x)))=↑((q:ℝ)*x) from h.upper_shift).le.trans
      (h.contact.down h.middle)
  rw [p.fr_br (p.brShift x h.left)]
  exact p.br_pow (p.brShift x h.left) _

include h in
theorem lower (a b : A) : Ge v (p.θ (r.row 0 (p.shift x*a) b)) (x:ℝ) := by
  obtain ⟨s,hs⟩ := h.shift_div
  have he : r.row 0 (p.shift x*a) b=p.shift x*(a+s*b) := by
    rw [Chart.row,p.fr_zero,p.fr_zero,hs]
    ring
  rw [he,map_mul]
  simpa only [add_zero] using (p.order x h.left).ge.mul (p.integral (a+s*b))

include h in
theorem first_floor {α β : E} (ha : Ge v α 0) (hb : Ge v β 0) :
    Ge v ((r.Y-r.Y^q)*β+factor p x*α) c := by
  have hq0 : 0≤(q:ℝ)*(x:ℝ) := mul_nonneg (by positivity) h.x0
  exact ((Positive.residual h.prime h.contact (h.x0.trans h.xle)).mul hb).down
      (by linarith) |>.add ((h.factor_val.ge.mul ha).down (by linarith [h.right]))

variable [IsDomain A]

include h in
theorem upper_formula (hz : p.θ (r.row 0 (p.shift x*a) b)=0) :
    ∃ α : E, Ge v α 0 ∧ p.θ (r.row 1 (p.shift x*a) b) =
      (r.Y-r.Y^q)*up p b + factor p x*α := by
  obtain ⟨c₀,hc⟩ := (p.ker _).mp hz
  change p.shift x*a+r.s*b=p.ξ*c₀ at hc
  have hd : p.shift x ∣ p.ξ*c₀ := by
    rw [← hc]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h.shift_div _)
  obtain ⟨d,rfl⟩ := p.saturated (p.xi_ne h.prime h.val) (p.order _ h.left).ne hd
  have he := congrArg (p.fr 1) hc
  simp only [map_add,map_mul] at he
  have hr : r.row 1 (p.shift x*a) b =
      (r.s-p.fr 1 r.s)*p.fr 1 b+p.fr 1 (p.shift x)*p.fr 1 p.ξ*p.fr 1 d := by
    rw [Chart.row,map_mul]
    linear_combination he
  refine ⟨up p d,p.integral _,?_⟩
  rw [hr]
  simp only [map_add,map_sub,map_mul,p.mapped r.hs,pow_one,Chart.Y,factor,up]

include h in
theorem coeff_floor (he : r.row 1 (p.shift x*a) b=p.ξ*d) :
    Ge v (p.θ d) ((q:ℝ)*x) := by
  have hd : p.fr 1 (p.shift x) ∣ p.ξ*d := by
    rw [← he,Chart.row,map_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h.upper_div _)
  obtain ⟨z,rfl⟩ := p.saturated (p.xi_ne h.prime h.val) h.upper_shift.ne hd
  rw [map_mul]
  simpa only [add_zero,up] using h.upper_shift.ge.mul (p.integral z)

end Zone
end FC.Thirteen
#print axioms FC.Thirteen.Zone.upper_formula
#print axioms FC.Thirteen.Zone.coeff_floor
