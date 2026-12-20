import Descent
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Group.Int.Even

/-! Elementary arithmetic of the two branches. No real normal form is needed. -/
namespace SFC3
variable {a b d m r : ℤ}

theorem Cubic.even_V {G : Cubic ℤ} (h : G.delta = 4*d) : 2 ∣ G.V := by
  apply even_iff_two_dvd.mp
  apply (Int.even_pow' (by decide : 2 ≠ 0)).mp
  unfold delta at h
  exact ⟨2*(d+G.U*G.W),by linear_combination h⟩

theorem Cubic.even_BC {G : Cubic ℤ} (h : G.delta = 4*d) (ha : 2 ∣ G.A) : 2 ∣ G.B*G.C := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := even_V h
  unfold V at hv
  exact ⟨u*G.D-v, by linear_combination G.D*hu - hv⟩

theorem Cubic.integral_K {G : Cubic ℤ} (h : G.delta = 4*d) :
    ∃ K : ℤ, 2*K = G.J ∧ K^2 = G.U^3+d*G.A^2 := by
  obtain ⟨v,hv⟩ := even_V h
  have e : 2*(G.B*G.U+G.A*v) = G.J := by
    unfold V at hv
    unfold J U
    linear_combination -G.A*hv
  refine ⟨_,e,?_⟩
  have hs := G.syzygy
  rw [h,← e] at hs
  apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
  linear_combination hs

theorem Cubic.D_equation {G : Cubic ℤ} (h : G.delta = 4*d) :
    4*d = G.A^2*G.D^2 + 2*G.B*(2*G.U-G.A*G.C)*G.D + (G.B^2-4*G.U)*G.C^2 := by
  rw [← h]
  unfold delta U V W
  ring

theorem Cubic.zero_factor {G : Cubic ℤ} (h : G.delta = 4*d) (ha : G.A = 0) :
    4*d = G.B^2*(4*G.B*G.D-3*G.C^2) := by
  rw [← h]
  unfold delta U V W
  rw [ha]
  ring

theorem monic_integral {q : ℚ} (hq : q^3+3*(b:ℚ)*q = 2*(a:ℚ)) :
    ∃ t : ℤ, q = t ∧ t^3+3*b*t = 2*a := by
  have hn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have h : q.num^3+3*b*q.num*(q.den:ℤ)^2 = 2*a*(q.den:ℤ)^3 := by
    have hr : (q.num:ℚ)^3+3*b*q.num*(q.den:ℚ)^2 = 2*a*(q.den:ℚ)^3 := by
      rw [← q.num_div_den] at hq
      field_simp at hq
      linear_combination hq
    exact_mod_cast hr
  have hc : IsCoprime (q.den:ℤ) (q.num^3) := q.isCoprime_num_den.symm.pow_right
  have hd : (q.den:ℤ) ∣ 1 := by
    apply hc.dvd_of_dvd_mul_left
    exact ⟨2*a*(q.den:ℤ)^2-3*b*q.num*q.den, by linear_combination h⟩
  have he : q.den = 1 := Nat.eq_one_of_dvd_one (by exact_mod_cast hd)
  have ht : q = q.num := by
    simpa only [he,Nat.cast_one,div_one] using q.num_div_den.symm
  exact ⟨q.num,ht,by simpa [he] using h⟩

theorem Descent.zero_root (z : Descent a b d m r) (hm : 0 < m)
    (M : BasisMap ℤ) (hM : M.det ≠ 0) (ha : ((reduced a b m r).change M).A = 0) :
    M.u ≠ 0 ∧ ∃ t : ℤ, ((m*M.p+r*M.u : ℤ) : ℚ)/M.u = t ∧ t^3+3*b*t = 2*a := by
  change (reduced a b m r).eval M.p M.u = 0 at ha
  have h := z.subst M.p M.u
  rw [ha,mul_zero] at h
  unfold source at h
  have hu : M.u ≠ 0 := by
    intro e
    simp [e] at h
    have hp : M.p = 0 := by
      by_contra hp
      exact pow_ne_zero 3 (mul_ne_zero hm.ne' hp) h.symm
    exact hM (by simp [BasisMap.det,e,hp])
  refine ⟨hu,monic_integral ?_⟩
  have hn : (M.u:ℚ) ≠ 0 := by exact_mod_cast hu
  have he := congrArg (fun x : ℤ => (x:ℚ)) h
  push_cast at he ⊢
  field_simp
  linear_combination -he

end SFC3
