import XJetMagnitude

/-! Compute the cubic for the actual homogeneous row at each embedding.
The denominator normalization is the sixth root of C/M. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.X
open Real

variable {K : Type} [Field K] {n A B C : ℕ}

def scale (A B C : ℕ) := cube (√(mag A B C C))

theorem sc_pos (h : Input n A B C) : 0<scale A B C :=
  cube_pos (Real.sqrt_pos.mpr (mag_pos h))

theorem sc_pow (A B C : ℕ) : (scale A B C)^3=√(mag A B C C) :=
  cube_pow (Real.sqrt_nonneg _)

theorem sc_log (h : Input n A B C) :
    6*log (scale A B C)=lg C-ht A B C := by
  have he : (scale A B C)^6=mag A B C C := by
    rw [show 6=3*2 by decide,pow_mul,sc_pow,Real.sq_sqrt (mag_pos h).le]
  have hc : 0<(C:ℝ) := by exact_mod_cast h.positive.2.2
  have hm : 0<(mx A B C:ℝ) := by exact_mod_cast mxpos h.hp
  have hl := congrArg log he
  rw [Real.log_pow,mag,Real.log_div hc.ne' hm.ne'] at hl
  simpa [ht,lg] using hl

theorem Root.unique {q x z w : ℝ} (hz : Root q x z) (hw : Root q x w) (hq : 0<q) :
    z=w := by
  obtain ⟨hz,t,ht,he⟩ := hz
  obtain ⟨hw,r,hr,hf⟩ := hw
  have ht' : t=r := (show Odd 3 by decide).pow_inj.mp (ht.trans hr.symm)
  subst r
  have hh : (z-w)*(z^2+z*w+w^2-3*t)=0 := by linear_combination he-hf
  have ha : 0<z^2-3*t := by
    apply pos_of_mul_pos_right _ hz.le
    linarith only [he,hq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by
    have h : 0<z^2+z*w+w^2-3*t := by linarith only [ha,mul_pos hz hw,sq_nonneg w]
    exact h.ne'))

namespace Marked
variable (r : Marked K A B C) (φ : K →+* ℂ)

def S := ‖φ r.lam‖^2+‖φ r.μ‖^2
def Y := ‖φ r.lam‖^2*‖φ r.μ‖^2
def Z := scale A B C*r.S φ
def infinity := log (Gauss.ellipsoid (φ r.ζ) (φ r.lam) (φ r.μ))/2

theorem ellipsoid :
    Gauss.ellipsoid (φ r.ζ) (φ r.lam) (φ r.μ)=√3*r.S φ := by
  apply Gauss.metric
  apply Gauss.zeta
  simpa only [map_add,map_one,map_pow,map_zero] using congrArg φ r.hz

variable [CharZero K]

theorem S_pos (h : Input n A B C) : 0<r.S φ := by
  have hm : r.μ≠0 := by intro e;apply (r.p.sides h).1;rw [←r.hm,e];norm_num
  have hm' : 0<‖φ r.μ‖ := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hm)
  unfold S
  positivity

theorem norms (h : Input n A B C) :
    ‖φ r.lam‖^3=‖1+φ r.p.t‖ ∧ ‖φ r.μ‖^3=‖1-φ r.p.t‖ := by
  constructor
  · rw [←norm_pow,←map_pow,r.cube h,map_mul,norm_mul,r.p.abs_i φ,one_mul,map_add,map_one]
  · rw [←norm_pow,←map_pow,r.hm,map_sub,map_one]

theorem S_cube (h : Input n A B C) :
    (r.S φ)^3=3*r.Y φ*r.S φ+2*(1+‖φ r.p.t‖^2) := by
  have hh := parallelogram_law_with_norm ℂ (1:ℂ) (φ r.p.t)
  rw [norm_one,← (r.norms φ h).1,← (r.norms φ h).2] at hh
  unfold S Y
  linear_combination hh

theorem Y_cube (h : Input n A B C) : (r.Y φ)^3=‖1-(φ r.p.t)^2‖^2 := by
  rw [Y,mul_pow,pow_right_comm ‖φ r.lam‖,pow_right_comm ‖φ r.μ‖,
    (r.norms φ h).1,(r.norms φ h).2,←mul_pow,←norm_mul]
  rw [show (1+φ r.p.t)*(1-φ r.p.t)=1-(φ r.p.t)^2 by ring]

theorem root (h : Input n A B C) : Root (lin A B C) (r.p.mixed φ) (r.Z φ) := by
  refine ⟨mul_pos (sc_pos h) (r.S_pos φ h),(scale A B C)^2*r.Y φ,?_,?_⟩
  · rw [mul_pow,r.Y_cube φ h,pow_right_comm (scale A B C),sc_pow,Real.sq_sqrt (mag_pos h).le]
    rfl
  · unfold lin Z
    rw [← r.p.abs_root φ]
    linear_combination (scale A B C)^3*r.S_cube φ h + 2*(1+‖φ r.p.t‖^2)*sc_pow A B C

theorem log_eq (h : Input n A B C) :
    r.infinity φ=log (r.Z φ)/2+log 3/4+(ht A B C-lg C)/12 := by
  rw [infinity,r.ellipsoid φ,Real.log_mul (by positivity) (r.S_pos φ h).ne',
    Real.log_sqrt (by norm_num),Z,Real.log_mul (sc_pos h).ne' (r.S_pos φ h).ne']
  linarith only [sc_log h]

end Marked
end FC.Fibre.X
#print axioms FC.Fibre.X.Marked.root
#print axioms FC.Fibre.X.Marked.log_eq
