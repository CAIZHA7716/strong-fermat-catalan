import FifthBounded

/- Recover the two possible integral pairs from the same eight rationals.
   The same lemma covers gcd 1 and gcd 2. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace SFC5
open FC.Mordell
variable {S D : ℤ} {u : ℚ}

theorem scale (hd : D ≠ 0) (he : u = (S:ℚ)/D) :
    ∃ k : ℤ, k ≠ 0 ∧ S = k*u.num ∧ D = k*(u.den:ℤ) := by
  have hne : (D:ℚ) ≠ 0 := by exact_mod_cast hd
  have hh : D*u.num = S*(u.den:ℤ) := by
    have hq : (D:ℚ)*u.num = S*(u.den:ℚ) := by
      rw [←coord,he];field_simp
    exact_mod_cast hq
  have ht : (u.den:ℤ) ∣ D := (reduced u).symm.dvd_of_dvd_mul_right
    ⟨S,hh.trans (mul_comm _ _)⟩
  obtain ⟨k,hk⟩ := ht
  refine ⟨k,?_,?_,hk.trans (mul_comm _ _)⟩
  · intro h;apply hd;rw [hk,h,mul_zero]
  · rw [hk] at hh
    apply mul_right_cancel₀ (show (u.den:ℤ) ≠ 0 by positivity)
    linear_combination -hh

def gaps : List ℤ := [1,4,6,8,12,13,19,180,254,1471,2081,4495,6357]

theorem recover_test : ∀ z ∈ reps, ∀ k ∈ ([1,2] : List ℤ),
    ((k*|z.1.num| = 1) ∧ (k*(z.1.den:ℤ) = 1 ∨ k*(z.1.den:ℤ) = 2)) ∨
    ∃ d ∈ gaps, 0 ≤ d ∧ d^2 < k*|z.1.num| ∧ k*|z.1.num| < (d+1)^2 := by
  decide +kernel

def PrimitiveTwo (S D : ℤ) : Prop := ∀ k : ℤ, k ∣ S → k ∣ D → k ∣ 2

theorem recover (hs : 0<S) (hd : D ≠ 0) (hc : PrimitiveTwo S D)
    (hu : u = (S:ℚ)/D) (hm : u^2 ∈ values) (hq : ∃ k : ℤ, S=k^2) :
    S = 1 ∧ (|D| = 1 ∨ |D| = 2) := by
  obtain ⟨k,hk,h₁,h₂⟩ := scale hd hu
  have hk' : |k| ∣ 2 := by
    have hg := hc k ⟨_,h₁⟩ ⟨_,h₂⟩
    rcases le_total 0 k with h|h
    · rwa [abs_of_nonneg h]
    · simpa [abs_of_nonpos h] using hg
  have hr : |k| ∈ ([1,2] : List ℤ) := by
    have hl := Int.le_of_dvd (show (0:ℤ)<2 by decide) hk'
    have hp := abs_pos.mpr hk
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  obtain ⟨z,hz,hh⟩ := List.mem_map.mp hm
  have e : |u.num|=|z.1.num| ∧ u.den=z.1.den := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh.symm with h|h <;> simp [h]
  have h₃ : S=|k| * |z.1.num| := by
    rw [←abs_of_pos hs,h₁,abs_mul,e.1]
  have h₄ : |D|=|k| * (z.1.den:ℤ) := by
    rw [h₂,abs_mul,e.2,abs_of_nonneg (Int.natCast_nonneg _)]
  rw [h₃,h₄]
  rcases recover_test z hz _ hr with h|⟨d,_,h₀,h₅,h₆⟩
  · exact h
  · obtain ⟨w,hw⟩ := hq
    exact (no_gap d h₀ h₅ h₆ (h₃.symm.trans hw)).elim

theorem cap_ratio (hd : D ≠ 0) (hS : |S| < 2^34) (hD : |D| < 2^34)
    (hu : u = (S:ℚ)/D) : H (u^2) < 2^68 := by
  obtain ⟨k,hk,h₁,h₂⟩ := scale hd hu
  have hk' : 1 ≤ |k| := by have := abs_pos.mpr hk;omega
  rw [h₁,abs_mul] at hS
  rw [h₂,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hD
  have hb : H u < 2^34 := max_lt
    (lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hk') hS)
    (lt_of_le_of_lt (le_mul_of_one_le_left (Int.natCast_nonneg _) hk') hD)
  rw [Hsq,show (2:ℤ)^68=(2^34)^2 by norm_num]
  exact (sq_lt_sq₀ (Hpos _).le (by positivity)).mpr hb

theorem quartic_recover (hs : 0<S) (hd : D ≠ 0) (hc : PrimitiveTwo S D)
    (hS : |S| < 2^34) (hD : |D| < 2^34) (hq : ∃ k : ℤ, S=k^2)
    (hf : ∃ w : ℤ, S^4+10*S^2*D^2+5*D^4=w^2) :
    S=1 ∧ (|D|=1 ∨ |D|=2) := by
  obtain ⟨w,hw⟩ := hf
  let u := (S:ℚ)/D
  have hn : (D:ℚ) ≠ 0 := by exact_mod_cast hd
  have he : Good (u^2) := by
    have hun : u ≠ 0 := div_ne_zero (by exact_mod_cast hs.ne') hn
    refine ⟨sq_pos_of_ne_zero hun,⟨u,rfl⟩,⟨(w:ℚ)/D^2,?_⟩⟩
    have hh : (S:ℚ)^4+10*S^2*D^2+5*D^4=w^2 := by exact_mod_cast hw
    unfold u;field_simp;linear_combination -hh
  exact recover hs hd hc rfl (bounded he (cap_ratio hd hS hD rfl)) hq

end SFC5
#print axioms SFC5.quartic_recover
