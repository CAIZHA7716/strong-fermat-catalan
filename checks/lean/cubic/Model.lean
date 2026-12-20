import Normal

namespace SFC3

variable {a b d m r g : ℤ}

/-- The modulus must divide both m and d here. For d = c, m = |c|^h
with h positive, one may take g = |c|. -/
theorem Descent.common_modulus (z : Descent a b d m r) (cop : Int.gcd b m = 1)
    (hgm : g ∣ m) (hgd : g ∣ d) :
    g ∣ (reduced a b m r).D ∧ ∀ x y : ℤ,
      (reduced a b m r).eval x y ≡ 3*r*x^2*y [ZMOD g] := by
  have hp : IsCoprime g (b^3) :=
    ((Int.isCoprime_iff_gcd_eq_one.mpr cop).symm.of_isCoprime_of_dvd_left hgm).pow_right
  have hD : g ∣ (reduced a b m r).D := by
    apply hp.dvd_of_dvd_mul_left
    have he := dvd_trans (dvd_pow_self m (by decide : 2 ≠ 0))
      (Int.modEq_iff_dvd.mp z.residue)
    have h := dvd_sub (dvd_mul_of_dvd_right hgd a) (dvd_trans hgm he)
    simpa only [sub_sub_cancel] using h
  refine ⟨hD, fun x y => ?_⟩
  obtain ⟨l,hl⟩ := hgm
  obtain ⟨n,hn⟩ := z.multiple
  obtain ⟨j,hj⟩ := hD
  apply Int.ModEq.symm
  refine Int.modEq_iff_dvd.mpr ⟨l*x^3 + 3*l*n*x*y^2 + j*y^3, ?_⟩
  rw [Cubic.eval, hn, hj, show (reduced a b m r).A = m from rfl,
    show (reduced a b m r).B = r from rfl, hl]
  ring

/-- No general divisibility of D by m or C by d. -/
theorem example_1_3 : (1 : ℤ)^2 + 3^3 = 7*2^2 ∧ Int.gcd 3 2 = 1 ∧
    3*(3 : ℤ) ≡ 1 [ZMOD 2^2] ∧ (reduced 1 3 2 3).C = 6 ∧
    (reduced 1 3 2 3).D = 13 ∧ ¬ (2 : ℤ) ∣ (reduced 1 3 2 3).D ∧
    ¬ (7 : ℤ) ∣ (reduced 1 3 2 3).C := by decide

noncomputable section
open Normal

theorem Cubic.change_comp (F : Cubic ℝ) (P Q : BasisMap ℝ) :
    (F.change P).change Q = F.change (P.comp Q) := by
  apply Cubic.ext_real
  intro x y
  rw [eval_change, eval_change, eval_change, BasisMap.fst_comp, BasisMap.snd_comp]

/-- Explicit real coordinates for every integral basis, with the same r and ρ. -/
theorem model (hm : 0 < m) (hd : d ≠ 0) (eq : a^2+b^3 = d*m^2)
    (cop : Int.gcd b m = 1) :
    ∃ (r : ℤ) (ρ : ℝ), Descent a b d m r ∧ ρ^3+3*b*ρ = 2*a ∧ star ρ b ≠ 0 ∧
      (P d m r ρ b).det = s d*t d ∧
      ∀ M : BasisMap ℤ, M.det = 1 ∨ M.det = -1 →
        let G := (reduced a b m r).change M
        let Q := (P d m r ρ b).comp M.real
        G.delta = 4*d ∧ (∃ x y, Int.gcd x y = 1 ∧ G.eval x y = m ∧ G.H x y = -b) ∧
        G.real = (standard d).change Q ∧ |Q.det| = t d ∧ Q.det ≠ 0 := by
  obtain ⟨r,z⟩ := descend hm eq cop
  obtain ⟨ρ,hρ,hD,hp,ha,hf⟩ := z.normal hm hd eq
  refine ⟨r,ρ,z,hρ,hD,hp,?_⟩
  intro M hM
  have h := z.unimodular M hM
  have hdet : |M.real.det| = 1 := by
    have hcast : M.real.det = (M.det : ℝ) := by simp [BasisMap.real, BasisMap.det]
    rw [hcast]
    rcases hM with e|e <;> rw [e] <;> norm_num
  have habs : |((P d m r ρ b).comp M.real).det| = t d := by
    rw [BasisMap.det_comp, abs_mul, ha, hdet, mul_one]
  refine ⟨h.1,h.2,?_,habs,abs_pos.mp ?_⟩
  · rw [Cubic.real_change, hf, Cubic.change_comp]
  · rw [habs]
    exact t_pos (by exact_mod_cast hd)

end
end SFC3
