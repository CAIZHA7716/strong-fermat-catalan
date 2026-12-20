import PureCubic

namespace SFC3.UnitCase.Triple
noncomputable section

variable {r : ℝ} {z : Triple}

theorem cof_nonneg (a b c : ℝ) : 0 ≤ cof a b c := by
  unfold cof
  linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]

theorem val_pos (h : Root r) (hz : z.norm = 1) : 0 < val r z := by
  have he := norm_formula h z
  rw [hz,Int.cast_one] at he
  by_contra! hn
  linarith only [he,mul_nonpos_of_nonpos_of_nonneg hn (cof_nonneg z.a (z.b*r) (z.c*r^2))]

theorem range_bound {a b c : ℝ} (hl : 1 ≤ a+b+c) (hu : a+b+c < 4)
    (he : (a+b+c)*cof a b c = 1) : -1 ≤ 3*a ∧ 3*a < 6 := by
  have hm := le_mul_of_one_le_left (cof_nonneg a b c) hl
  rw [he] at hm
  have hi : (3*a-(a+b+c))^2+3*(b-c)^2 ≤ 4 := by unfold cof at hm; linarith only [hm]
  have hh : |3*a-(a+b+c)| ≤ 2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [sq_abs]
    linarith only [hi,sq_nonneg (b-c)]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  constructor <;> linarith only [hl,hu,h₁,h₂]

theorem bit {a : ℤ} {w : ℝ} (hw : 1 ≤ w)
    (ha : -1 ≤ 3*((a:ℝ)*w) ∧ 3*((a:ℝ)*w) < 6) : a = 0 ∨ a = 1 := by
  have hl : -1 < a := by
    by_contra! h
    have e : (a:ℝ) ≤ -1 := by exact_mod_cast h
    linarith only [ha.1,mul_le_mul_of_nonneg_right e (zero_le_one.trans hw),hw]
  have hu : a < 2 := by
    by_contra! h
    have e : (2:ℝ) ≤ a := by exact_mod_cast h
    linarith only [ha.2,mul_le_mul_of_nonneg_right e (zero_le_one.trans hw),hw]
  omega

theorem binary_box (h : Root r) (hz : z.norm = 1) (hl : 1 ≤ val r z)
    (hu : val r z < 4) :
    (z.a = 0 ∨ z.a = 1) ∧ (z.b = 0 ∨ z.b = 1) ∧ (z.c = 0 ∨ z.c = 1) := by
  have he := norm_formula h z
  rw [hz,Int.cast_one] at he
  unfold val at hl hu he
  have hb := h.low.le
  have hc : 1 ≤ r^2 := by nlinarith only [hb]
  refine ⟨bit (w := 1) le_rfl ?_,bit hb ?_,bit hc ?_⟩
  · rw [mul_one]
    exact range_bound hl hu he
  · apply range_bound (b := (z.c:ℝ)*r^2) (c := (z.a:ℝ))
    · linarith only [hl]
    · linarith only [hu]
    · unfold cof at *
      linear_combination he
  · apply range_bound (b := (z.a:ℝ)) (c := (z.b:ℝ)*r)
    · linarith only [hl]
    · linarith only [hu]
    · unfold cof at *
      linear_combination he

theorem reduced_one (h : Root r) (hz : z.norm = 1) (hl : 1 ≤ val r z)
    (hu : val r z < val r v) : z = 1 := by
  obtain ⟨ha,hb,hc⟩ := binary_box h hz hl (hu.trans (val_v h).2)
  have hne : z ≠ v := fun e => (lt_irrefl _) (e ▸ hu)
  obtain ⟨a,b,c⟩ := z
  simp only [norm,one_def,v,mk.injEq] at hz ha hb hc hne ⊢
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    norm_num at *

theorem ge_one_power (h : Root r) (hz : z.norm = 1) (hl : 1 ≤ val r z) :
    ∃ n : ℕ, z = v^n := by
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near hl (val_v h).1
  have hu := pow_pos (val_u_pos h) n
  have hi : val r v ^ n * val r u ^ n = 1 := by
    rw [mul_comm,← val_pow h,← val_pow h,← val_mul h,cancel,val_one]
  have e : z*u^n = 1 := by
    apply reduced_one h (by rw [norm_pow_u,hz])
    · rw [val_mul h,val_pow h]
      exact hi.symm.trans_le (mul_le_mul_of_nonneg_right h₁ hu.le)
    · rw [val_mul h,val_pow h]
      rw [pow_succ'] at h₂
      have he := mul_lt_mul_of_pos_right h₂ hu
      rwa [mul_assoc,hi,mul_one] at he
  exact ⟨n,by rw [← one_mul (v^n),← e,mul_assoc,cancel,mul_one]⟩

theorem unit_powers (h : Root r) (hz : z.norm = 1) :
    (∃ n : ℕ, z = u^n) ∨ ∃ n : ℕ, z = v^n := by
  have hp := val_pos h hz
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1 / val r z) (val_v h).1
  have hl : 1 ≤ val r (z*v^m) := by
    rw [val_mul h,val_pow h,mul_comm]
    exact ((div_lt_iff₀ hp).mp hm).le
  obtain ⟨n,he⟩ := ge_one_power h (by rwa [norm_pow_v]) hl
  have hz' : z = u^m*v^n := by rw [← he,mul_left_comm,cancel,mul_one]
  rcases le_total m n with hmn|hnm
  · right
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact ⟨k,by rw [hz',pow_add,← mul_assoc,cancel,one_mul]⟩
  · left
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact ⟨k,by rw [hz',pow_add,mul_comm (u^n),mul_assoc,cancel,mul_one]⟩

end
end SFC3.UnitCase.Triple
