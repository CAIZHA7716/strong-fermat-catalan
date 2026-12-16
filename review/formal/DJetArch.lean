import DJetBase
import SixHeightArch

/-! Both square roots are real in every embedding. The two cubic
norms can swap, while their sum and the resulting height stay fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.D
open Real Mark

variable {K : Type} [Field K] {A B C n : ℕ} {x : K}

theorem image_sq (φ : K →+* ℂ) (hx : x^2=(n:K)) :
    ∃ t : ℝ, φ x=t ∧ t^2=n := by
  have he : (φ x)^2=(↑(√(n:ℝ)):ℂ)^2 := by
    rw [←map_pow,hx,map_natCast,←Complex.ofReal_pow,Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact ⟨√(n:ℝ),h,Real.sq_sqrt (by positivity)⟩
  exact ⟨-√(n:ℝ),by rw [Complex.ofReal_neg];exact h,by rw [neg_sq,Real.sq_sqrt (by positivity)]⟩

theorem sign_pair {b c s t : ℝ} (hb : b^2=s^2) (hc : c^2=t^2) :
    cube ((c+b)^2)+cube ((c-b)^2)=cube ((s+t)^2)+cube ((s-t)^2) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with h|h
  · subst s
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with e|e
    · subst t
      rw [add_comm c b,show (c-b)^2=(b-c)^2 by ring]
    · rw [e,show (-t+b)^2=(b-t)^2 by ring,show (-t-b)^2=(b+t)^2 by ring,add_comm]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with e|e
    · subst t
      rw [h,show (c+ -s)^2=(s-c)^2 by ring,show (c- -s)^2=(s+c)^2 by ring,add_comm]
    · rw [h,e,show (-t+ -s)^2=(s+t)^2 by ring,show (-t- -s)^2=(s-t)^2 by ring]

namespace Root
variable (r : Root K B C)

def infinity (φ : K →+* ℂ) := log (Gauss.ellipsoid (φ r.z) (φ r.L) (φ r.R))/2

theorem standard_z (φ : K →+* ℂ) : standard (φ r.z) := by
  apply Gauss.zeta
  rw [←map_pow,←map_add,←map_one φ,←map_add,r.hz,map_zero]

theorem norm_sum (φ : K →+* ℂ) :
    ‖φ r.L‖^2 + ‖φ r.R‖^2 = plus6 B C + minus6 B C := by
  obtain ⟨b,hb,eb⟩ := image_sq φ r.hb
  obtain ⟨c,hc,ec⟩ := image_sq φ r.hc
  have hl : (φ r.L)^3=(((c+b:ℝ)):ℂ) := by rw [←map_pow,r.hl,map_add,hb,hc,Complex.ofReal_add]
  have hr : (φ r.R)^3=(((c-b:ℝ)):ℂ) := by rw [←map_pow,r.hr,map_sub,hb,hc,Complex.ofReal_sub]
  rw [Six.norm_cubic hl,Six.norm_cubic hr,plus6,minus6]
  exact sign_pair (eb.trans (Real.sq_sqrt (by positivity)).symm)
    (ec.trans (Real.sq_sqrt (by positivity)).symm)

theorem infinity_eq (h : Input A B C) (φ : K →+* ℂ) :
    r.infinity φ=outer6 B C := by
  have hc : 0<(C:ℝ) := by exact_mod_cast h.hp.2.2.1
  have h1 : 0<plus6 B C := cube_pos (by positivity)
  have h2 : 0≤minus6 B C := cubert_nonneg (sq_nonneg _)
  rw [infinity,Gauss.metric _ _ _ (r.standard_z φ),r.norm_sum,
    log_mul (by positivity) (add_pos_of_pos_of_nonneg h1 h2).ne',log_sqrt (by norm_num)]
  unfold outer6
  ring

theorem irrational (h : Input A B C) (hall : Refined.All6) (φ : K →+* ℂ) :
    ¬RationalPoint (φ r.z) (φ r.U) := by
  obtain ⟨b,hb,eb⟩ := image_sq φ r.hb
  obtain ⟨c,hc,ec⟩ := image_sq φ r.hc
  have hb0 : b≠0 := by
    intro e
    have hB : 0<(B:ℝ) := by exact_mod_cast h.hp.2.1
    rw [e,zero_pow (by decide)] at eb
    linarith
  have hc0 : c≠0 := by
    intro e
    have hC : 0<(C:ℝ) := by exact_mod_cast h.hp.2.2.1
    rw [e,zero_pow (by decide)] at ec
    linarith
  have h₁ : φ r.X*φ r.Y≠0 := by
    rw [←map_mul,r.product h,map_neg,map_natCast]
    exact neg_ne_zero.mpr (by exact_mod_cast h.hp.1.ne')
  have hu : (φ r.U)^3*φ r.Y=φ r.X := by
    rw [←map_pow,r.cube_eq,map_div₀,div_mul_cancel₀ _ (right_ne_zero_of_mul h₁)]
  rw [X,Y,map_sub,map_add,hb,hc] at hu
  apply hall _ _ (b/c) (r.standard_z φ) (div_ne_zero hb0 hc0)
  rw [Complex.ofReal_div]
  have hc' : (c:ℂ)≠0 := by exact_mod_cast hc0
  field_simp [hc']
  linear_combination hu

end Root
end FC.Fibre.D
#print axioms FC.Fibre.D.Root.infinity_eq
#print axioms FC.Fibre.D.Root.irrational
