import Six13Base
import SixHeightArch

/-! Signed archimedean evaluation at one mark, uniformly in all its conjugates.
At negative C both squared norms of cubic roots are the cube root of B.
In particular the normalized cubic has the exact endpoint x=1, z=2. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

namespace FC.Fibre.Six13
open Real Mark
variable {K : Type} [Field K] {a B C c : ℕ}

private theorem equal_pair {u v w : ℝ}
    (hs : u+v=2*w) (hp : u*v=w^2) : u=w ∧ v=w := by
  have h : (u-v)^2=0 := by linear_combination (u+v+2*w)*hs-4*hp
  have he := sq_eq_zero_iff.mp h
  constructor <;> linarith only [he,hs]

namespace Root
variable (r : Root K a B C)

def infinity (φ : K →+* ℂ) : ℝ := log (Gauss.ellipsoid (φ r.z) (φ r.L) (φ r.R))/2

theorem standard_z (φ : K →+* ℂ) : standard (φ r.z) := by
  apply Gauss.zeta
  rw [←map_pow,←map_add,←map_one φ,←map_add,r.hz,map_zero]

def positive (h : a^2+C≠B) : Six.Root K a C :=
  ⟨r.z,r.y,r.L,r.R,r.hz,by rw [r.hy,ite_eq_right h],r.hl,r.hr⟩

theorem negative_pair (h : a^2+C=B) (φ : K →+* ℂ) :
    ‖φ r.L‖^2=cube B ∧ ‖φ r.R‖^2=cube B := by
  have hy : (φ r.y)^2= -(C:ℂ) := by rw [←map_pow,r.hy,ite_eq_left h,map_neg,map_natCast]
  have hn : ‖φ r.y‖^2=(C:ℝ) := by rw [←norm_pow,hy,norm_neg];simp
  have hl : (φ r.L)^3=(a:ℂ)+φ r.y := by rw [←map_pow,r.hl,map_add,map_natCast]
  have hr : (φ r.R)^3=(a:ℂ)-φ r.y := by rw [←map_pow,r.hr,map_sub,map_natCast]
  have hs : ‖(φ r.L)^3‖^2 + ‖(φ r.R)^3‖^2=2*(B:ℝ) := by
    rw [hl,hr,parallelogram_law_with_norm ℂ,hn,←h]
    simp
  have hp : ‖(φ r.L)^3‖^2 * ‖(φ r.R)^3‖^2=(B:ℝ)^2 := by
    rw [←mul_pow,←norm_mul,hl,hr,←sq_sub_sq,hy,sub_neg_eq_add,
      ←Nat.cast_pow,←Nat.cast_add,h]
    simp
  obtain ⟨hL,hR⟩ := equal_pair hs hp
  constructor
  · apply (show Odd 3 by decide).pow_inj.mp
    rw [pow_right_comm,←norm_pow,hL,cube_pow (by positivity)]
  · apply (show Odd 3 by decide).pow_inj.mp
    rw [pow_right_comm,←norm_pow,hR,cube_pow (by positivity)]

theorem negative_height (hp : Input a B C) (h : a^2+C=B) (φ : K →+* ℂ) :
    r.infinity φ = arch6 (a^2) B C 2 := by
  have hb : 0<(B:ℝ) := by exact_mod_cast hp.hp.2.1
  have hm : mx (a^2) B C=B := by unfold mx;omega
  obtain ⟨hl,hr⟩ := r.negative_pair h φ
  have hn := cube_pos hb
  have hc := congrArg log (cube_pow hb.le)
  rw [log_pow] at hc
  norm_num only [Nat.cast_ofNat] at hc
  rw [infinity,Gauss.metric _ _ _ (r.standard_z φ),hl,hr,←two_mul,
    log_mul (by positivity) (by positivity),log_sqrt (by norm_num),
    log_mul (by positivity) hn.ne',arch6,ht,hm,lg]
  linarith only [hc]

theorem surface (hp : Input a B C) :
    ∃ x z, Local6.Surface (a^2) B C x z ∧ ∀ φ, r.infinity φ=arch6 (a^2) B C z := by
  by_cases h : a^2+C=B
  · refine ⟨1,2,?_,r.negative_height hp h⟩
    have hm : mx (a^2) B C=B := by unfold mx;omega
    norm_num [Local6.Surface,hm]
  have he : a^2+B=C ∨ B+C=a^2 := by have := hp.hp.2.2.2.2.2.2;omega
  obtain ⟨x,z,hs,ho⟩ := surface6 hp.hp he
  exact ⟨x,z,hs,fun φ => ((r.positive h).infinity_eq ⟨hp.hp,he⟩ φ).trans ho⟩

variable (u : Root K a B (c^13))

theorem irrational (hp : Input a B (c^13)) (hn : a^2+c^13=B → Thirteen.Negative a c)
    (φ : K →+* ℂ) : ¬RationalPoint (φ u.z) (φ u.U) := by
  by_cases h : a^2+c^13=B
  · have hy : (φ u.y)^2= -(c:ℂ)^13 := by
      rw [←map_pow,u.hy,ite_eq_left h,map_neg,map_natCast,Nat.cast_pow]
    have ha : (a:ℂ)≠0 := by exact_mod_cast hp.apos.ne'
    have h₁ : φ u.X*φ u.Y≠0 := by
      rw [←map_mul]
      rcases u.product hp with hh|hh
      · rw [hh,map_natCast];exact_mod_cast hp.hp.2.1.ne'
      · rw [hh,map_neg,map_natCast];exact neg_ne_zero.mpr (by exact_mod_cast hp.hp.2.1.ne')
    have hu : (φ u.U)^3*φ u.Y=φ u.X := by
      rw [←map_pow,u.cube_eq,map_div₀,div_mul_cancel₀ _ (right_ne_zero_of_mul h₁)]
    rw [X,Y,map_sub,map_add,map_natCast] at hu
    apply hn h _ _ (φ u.y/a) (u.standard_z φ)
    · rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ ha),hy]
    · field_simp
      linear_combination hu
  have he : a^2+B=c^13 ∨ B+c^13=a^2 := by have := hp.hp.2.2.2.2.2.2;omega
  exact (u.positive h).irrational ⟨hp.hp,he⟩ φ (fun _ _ _ => Mark.nonrat6)

end Root
end FC.Fibre.Six13
#print axioms FC.Fibre.Six13.Root.surface
#print axioms FC.Fibre.Six13.Root.irrational
