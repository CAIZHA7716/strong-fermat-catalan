import PositiveGainKernel

/-! Both zero-weight pair estimates from the same first upper
reading. The unscaled pivot m at p*u is divided by p exactly once. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FC.Positive
open Real
variable {p c d δ a b : ℝ}

def Approx (D : WithTop ℝ) (δ : ℝ) := ↑δ=D ∨ (D=⊤ ∧ 1≤δ)

theorem Approx.exists_ge {D : WithTop ℝ} (hd : ↑d ≤ D) :
    ∃ δ : ℝ, Approx D δ ∧ d≤δ := by
  by_cases h : D=⊤
  · exact ⟨max 1 d,Or.inr ⟨h,le_max_left _ _⟩,le_max_right _ _⟩
  obtain ⟨δ,hδ⟩ := WithTop.ne_top_iff_exists.mp h
  exact ⟨δ,Or.inl hδ,WithTop.coe_le_coe.mp (hd.trans_eq hδ.symm)⟩

def e₂ (p δ : ℝ) := min 1 (p * max 0 (-δ))
def eY (p δ : ℝ) := min 1 (p * max 0 δ)
def high (p c δ : ℝ) := min (c+e₂ p δ) (1+eY p δ)
def highNext (p δ : ℝ) :=
  if -1/p≤δ then 0 else min (p*(-δ)-1) (1+δ)

theorem transport_totals (hp : 2≤p) (δ : ℝ) :
    min 0 δ * p + e₂ p δ = min 0 (δ*p+1) ∧
    min 0 δ * p + eY p δ = min (δ*p) 1 := by
  have hp0 : 0≤p := by linarith
  unfold e₂ eY
  rcases le_total δ 0 with h|h
  · have hdp := mul_nonpos_of_nonpos_of_nonneg h hp0
    rw [min_eq_right h,max_eq_right (neg_nonneg.mpr h),max_eq_left h,
      mul_zero,min_eq_right zero_le_one,add_zero,min_eq_left (hdp.trans zero_le_one)]
    rw [← min_add_add_left,show δ*p+p*(-δ)=0 by ring,min_comm (δ*p+1)]
    exact ⟨rfl,rfl⟩
  · have hdp := mul_nonneg h hp0
    rw [min_eq_left h,max_eq_left (neg_nonpos.mpr h),max_eq_right h,
      mul_zero,zero_mul,min_eq_right zero_le_one,zero_add,zero_add,
      min_eq_left (by linarith : 0≤δ*p+1),mul_comm p δ,min_comm (δ*p)]
    exact ⟨rfl,rfl⟩

theorem pair_first (hp : 2≤p) (hd : d≤δ) (ha : high p c δ ≤ a) :
    Zero.J p c d ≤ min 0 δ + a/p := by
  have hp0 : 0<p := by linarith
  have hdp := mul_le_mul_of_nonneg_right hd hp0.le
  have h₁ : Zero.J p c d * p ≤ c :=
    (le_div_iff₀ hp0).mp (min_le_left _ _)
  have h₂ : Zero.J p c d * p ≤ d*p+1 := by
    have h : Zero.J p c d ≤ d+1/p := (min_le_right _ _).trans (min_le_left _ _)
    simpa only [add_mul,div_mul_cancel₀ _ hp0.ne'] using mul_le_mul_of_nonneg_right h hp0.le
  have h₃ : Zero.J p c d * p ≤ 2 :=
    (le_div_iff₀ hp0).mp ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have h₄ : Zero.J p c d * p ≤ d*p+(c+1) := by
    have h : Zero.J p c d ≤ d+(c+1)/p := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [add_mul,div_mul_cancel₀ _ hp0.ne'] using mul_le_mul_of_nonneg_right h hp0.le
  rw [← mul_le_mul_iff_of_pos_right hp0,add_mul,div_mul_cancel₀ _ hp0.ne']
  apply le_trans _ (add_le_add_right ha _)
  obtain ⟨h₂',hY'⟩ := transport_totals hp δ
  rw [high,← min_add_add_left]
  apply le_min
  · rw [add_left_comm,h₂',← min_add_add_left]
    exact le_min (by linarith only [h₁]) (by linarith only [h₄,hdp])
  · rw [add_left_comm,hY',← min_add_add_left]
    exact le_min (by linarith only [h₂,hdp]) (by linarith only [h₃])

theorem pair_second (hp : 2≤p) (hd : d≤δ) (ha : high p 0 δ ≤ a)
    (hb : highNext p δ ≤ b) :
    Zero.off p d ≤ min 0 δ + (a+b)/p := by
  have hp0 : 0<p := by linarith
  unfold highNext at hb
  split at hb
  · next he =>
    rw [neg_div] at he
    have hh := pair_first hp (le_refl δ) ha
    rw [Zero.J_zero hp0,min_eq_left (by linarith : 0≤δ+1/p)] at hh
    apply (show Zero.off p d≤0 from min_le_left _ _).trans
    exact hh.trans (add_le_add_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hb) hp0.le) _)
  · next he =>
    have hδ : δ≤0 := by
      have : -1/p<0 := div_neg_of_neg_of_pos (by norm_num) hp0
      linarith
    have ht : 1≤p*(-δ) := by
      have := (lt_div_iff₀ hp0).mp (lt_of_not_ge he)
      linarith
    rw [high,e₂,eY,max_eq_right (neg_nonneg.mpr hδ),max_eq_left hδ,
      min_eq_left ht,mul_zero,min_eq_right zero_le_one,zero_add,add_zero,min_self] at ha
    rw [min_eq_right hδ,← mul_le_mul_iff_of_pos_right hp0,add_mul,div_mul_cancel₀ _ hp0.ne']
    have h₀ := mul_le_mul_of_nonneg_right
      (show Zero.off p d ≤ 0 from min_le_left _ _) hp0.le
    have h₁ : Zero.off p d * p ≤ 2+(p+1)*d := (le_div_iff₀ hp0).mp (min_le_right _ _)
    have h₂ := mul_le_mul_of_nonneg_left hd (by linarith : 0≤p+1)
    rcases min_le_iff.mp hb with h|h
    · linarith only [ha,h,h₀]
    · linarith only [ha,h,h₁,h₂]

end FC.Positive
#print axioms FC.Positive.pair_first
#print axioms FC.Positive.pair_second
