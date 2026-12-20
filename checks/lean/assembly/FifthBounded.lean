import FifthTable
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace SFC5
open FC.Mordell

variable {x t r u v : ℚ}

theorem no_gap {z y : ℤ} (d : ℤ) (hd : 0 ≤ d)
    (h1 : d^2 < z) (h2 : z < (d+1)^2) (h : z=y^2) : False := by
  rw [h,←sq_abs y] at h1 h2
  have hm : d < |y| := (sq_lt_sq₀ hd (abs_nonneg _)).mp h1
  have hn : |y| < d+1 := (sq_lt_sq₀ (abs_nonneg _) (by omega)).mp h2
  omega

theorem tiny {m n l : ℤ} (hm : 0 < m) (hn : 0 < n)
    (ht : m ≤ 3) (hu : n ≤ 3) (he : m^4+10*m^2*n^2+5*n^4=l^2) :
    n=m ∨ n=2*m := by
  interval_cases m <;> interval_cases n <;> norm_num at he ⊢
  · exact no_gap 22 (by decide) (by decide) (by decide) he
  · exact no_gap 7 (by decide) (by decide) (by decide) he
  · exact no_gap 27 (by decide) (by decide) (by decide) he
  · exact no_gap 13 (by decide) (by decide) (by decide) he
  · exact no_gap 22 (by decide) (by decide) (by decide) he

theorem base (hg : Good x) (h : H x < 16) : x ∈ values := by
  obtain ⟨hp,⟨u,hu⟩,⟨v,hv⟩⟩ := hg
  let a := |u|
  have ha : x=a^2 := by simpa [a] using hu
  have hn : 0<a := abs_pos.mpr (by intro z;rw [hu,z] at hp;norm_num at hp)
  have hlow : H a ≤ 3 := by
    rw [ha,Hsq] at h
    by_contra! h4
    have := pow_le_pow_left₀ (show (0:ℤ)≤4 by decide) (show 4 ≤ H a by omega) 2
    linarith only [h,this]
  have he : IsSquare (a.num^4+10*a.num^2*(a.den:ℤ)^2+5*(a.den:ℤ)^4) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨v*a.den^2,?_⟩
    push_cast
    rw [←coord,←sq,mul_pow v,hv,ha];ring
  obtain ⟨l,hl⟩ := he
  rw [←sq] at hl
  have hp' := Rat.num_pos.mpr hn
  have hq' : 0 < (a.den:ℤ) := by exact_mod_cast a.den_pos
  obtain ⟨hm,hq⟩ := max_le_iff.mp hlow
  have hm' := le_trans (le_abs_self _) hm
  have hd : (a.den:ℚ) ≠ 0 := by positivity
  rcases tiny hp' hq' hm' hq hl with e|e
  · have hh : a=1 := by
      apply mul_right_cancel₀ hd
      rw [coord,one_mul];exact_mod_cast e.symm
    rw [ha,hh];decide +kernel
  · have hh : a=1/2 := by
      have ee : (a.den:ℚ) = 2*a.num := by exact_mod_cast e
      apply mul_right_cancel₀ hd
      rw [coord,ee];ring
    rw [ha,hh];decide +kernel

theorem parent_mem (hp : Parent (u^2) r) (hv : v^2=(u^2)^2+10*u^2+5) :
    r ∈ moves u v := by
  unfold moves
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases hp with h|⟨p,q,he,hf,h⟩
  · exact Or.inl h
  right
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he.symm with h₁|h₁ <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hf.trans hv.symm) with h₂|h₂ <;>
    rw [h,h₁,h₂]
  · exact Or.inl rfl
  · right;ring
  · right;ring
  · left;ring

theorem jump (ht : t ∈ values) (hp : Parent t r)
    (hd : Double x r) (hb : H x < 2^68) : x ∈ values := by
  obtain ⟨z,hz,he⟩ := List.mem_map.mp ht
  subst t
  obtain ⟨hv,hk⟩ := closed z hz
  have hr := parent_mem hp hv
  have hd' : dup r = x := by
    apply (div_eq_iff ?_).mpr
    · linear_combination -hd.1
    · rw [mul_assoc]
      exact mul_ne_zero (by norm_num) hd.2
  have hh := hk r hr
  rw [hd'] at hh
  exact hh.resolve_left (not_le.mpr hb)

/-- The 68-bit table is a consequence of strict height descent,
    the nine seeds and the 24 explicit reverse images. -/
theorem bounded (hx : Good x) (hb : H x < 2^68) : x ∈ values := by
  suffices ∀ n : ℕ, ∀ y : ℚ, Good y → H y < 2^68 → H y < n → y ∈ values by
    exact this (2^68) x hx hb (by exact_mod_cast hb)
  intro n
  induction n with
  | zero =>
      intro y _ _ h
      have := Hpos y
      omega
  | succ n ih =>
      intro y hy hu hn
      rcases lt_or_ge (H y) 16 with h|h
      · exact base hy h
      obtain ⟨t,r,ht,hp,hd,hq⟩ := decreases hy h
      exact jump (ih t ht (hq.trans hu) (by omega)) hp hd hu

theorem exact_table : x ∈ values ↔ Good x ∧ H x < 2^68 := by
  refine ⟨?_, fun h => bounded h.1 h.2⟩
  intro h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  have hh : ∀ z ∈ reps, 0 < z.1^2 ∧ H (z.1^2) < 2^68 := by decide +kernel
  exact ⟨⟨(hh z hz).1,⟨z.1,rfl⟩,⟨z.2,(closed z hz).1⟩⟩,(hh z hz).2⟩

end SFC5
#print axioms SFC5.exact_table
