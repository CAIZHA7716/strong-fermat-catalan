import SixJetBase
import Refined23

/-! At each complex embedding, the two cubic coordinates reduce to
the two real cube roots in ArchSix, in either order. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.Six
open Real Mark
variable {K : Type} [Field K] {a B C : ℕ}

theorem norm_cubic {z : ℂ} {t : ℝ} (h : z^3=t) :
    ‖z‖^2=cube (t^2) := by
  apply (show Odd 3 by decide).pow_inj.mp
  rw [pow_right_comm ‖z‖,←norm_pow,h,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    cube_pow (sq_nonneg t)]

namespace Root
variable (r : Root K a C)

def infinity (φ : K →+* ℂ) : ℝ := log (Gauss.ellipsoid (φ r.z) (φ r.L) (φ r.R))/2

theorem standard_z (φ : K →+* ℂ) : standard (φ r.z) := by
  apply Gauss.zeta
  rw [←map_pow,←map_add,←map_one φ,←map_add,r.hz,map_zero]

theorem image_y (φ : K →+* ℂ) :
    ∃ t : ℝ, φ r.y=t ∧ t^2=C := by
  have hy : (φ r.y)^2=(C:ℂ) := by rw [←map_pow,r.hy,map_natCast]
  have hc : 0≤(C:ℝ) := by positivity
  have hr : (φ r.y)^2=(↑(√(C:ℝ)):ℂ)^2 := by
    rw [hy,←Complex.ofReal_pow,Real.sq_sqrt hc,Complex.ofReal_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h|h
  · exact ⟨√(C:ℝ),h,Real.sq_sqrt hc⟩
  exact ⟨-√(C:ℝ),by rw [Complex.ofReal_neg];exact h,by rw [neg_sq,Real.sq_sqrt hc]⟩

theorem norm_sum (φ : K →+* ℂ) :
    ‖φ r.L‖^2 + ‖φ r.R‖^2 = plus6 (a^2) C + minus6 (a^2) C := by
  obtain ⟨t,hy,ht⟩ := r.image_y φ
  have hl : (φ r.L)^3=(((a:ℝ)+t:ℝ):ℂ) := by
    rw [←map_pow,r.hl,map_add,map_natCast,hy,Complex.ofReal_add,Complex.ofReal_natCast]
  have hr : (φ r.R)^3=(((a:ℝ)-t:ℝ):ℂ) := by
    rw [←map_pow,r.hr,map_sub,map_natCast,hy,Complex.ofReal_sub,Complex.ofReal_natCast]
  rw [norm_cubic hl,norm_cubic hr,plus6,minus6,Nat.cast_pow,
    Real.sqrt_sq (by positivity : 0≤(a:ℝ))]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans (Real.sq_sqrt
    (by positivity : 0≤(C:ℝ))).symm) with h|h
  · rw [h]
  · rw [h,←sub_eq_add_neg,sub_neg_eq_add,add_comm]

theorem infinity_eq (hp : Input a B C) (φ : K →+* ℂ) :
    r.infinity φ=outer6 (a^2) C := by
  have hc : 0<(C:ℝ) := by exact_mod_cast hp.hp.2.2.1
  have h1 : 0<plus6 (a^2) C := cube_pos (by positivity)
  have h2 : 0≤minus6 (a^2) C := cubert_nonneg (sq_nonneg _)
  rw [infinity,Gauss.metric _ _ _ (r.standard_z φ),r.norm_sum,
    log_mul (by positivity) (add_pos_of_pos_of_nonneg h1 h2).ne',log_sqrt (by norm_num)]
  unfold outer6
  ring

theorem irrational (hp : Input a B C) (φ : K →+* ℂ) (hall : Refined.All6) :
    ¬RationalPoint (φ r.z) (φ r.U) := by
  obtain ⟨t,hy,ht⟩ := r.image_y φ
  have ha : (a:ℂ)≠0 := by exact_mod_cast hp.apos.ne'
  have ht0 : t≠0 := by
    intro h0
    have hc : 0<(C:ℝ) := by exact_mod_cast hp.hp.2.2.1
    rw [h0,zero_pow (by decide)] at ht
    linarith
  have h₁ : φ r.X*φ r.Y≠0 := by
    rw [←map_mul]
    rcases r.product hp with h|h
    · rw [h,map_natCast];exact_mod_cast hp.hp.2.1.ne'
    · rw [h,map_neg,map_natCast];exact neg_ne_zero.mpr (by exact_mod_cast hp.hp.2.1.ne')
  have hu : (φ r.U)^3*φ r.Y=φ r.X := by
    rw [←map_pow,r.cube_eq,map_div₀,div_mul_cancel₀ _ (right_ne_zero_of_mul h₁)]
  rw [X,Y,map_sub,map_add,map_natCast,hy] at hu
  apply hall _ _ (t/a) (r.standard_z φ) (div_ne_zero ht0 (by exact_mod_cast hp.apos.ne'))
  rw [Complex.ofReal_div,Complex.ofReal_natCast]
  field_simp
  linear_combination hu

end Root
end FC.Fibre.Six
#print axioms FC.Fibre.Six.Root.infinity_eq
#print axioms FC.Fibre.Six.Root.irrational
