import Representative
import LengthTest
import LatticeRoot

namespace SFC3.Scaled
open Normal
noncomputable section

variable {a b d m M g K : ℤ} {P : BasisMap ℝ} {T N : BasisMap ℤ} {G : Cubic ℤ}

/-- Obtain the real model from the full constructor, before forgetting its witnesses. -/
theorem representative_form (hm : 0 < m) (hd : d ≠ 0) (eq : a^2+b^3 = d*m^2)
    (cop : Int.gcd b m = 1) :
    ∃ (G : Cubic ℤ) (A : BasisMap ℝ), Representative a b d m G ∧ Form d G A := by
  obtain ⟨r,ρ,N,_,_,hD,hu,_,he,hr⟩ := representative hm hd eq cop
  have hn : |N.real.det| = 1 := by
    have hc : N.real.det = (N.det:ℝ) := by simp [BasisMap.real,BasisMap.det]
    rw [hc]
    rcases hu with h|h <;> rw [h] <;> norm_num
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  refine ⟨_,_,hr,hd',he,?_⟩
  rw [BasisMap.det_comp,abs_mul,P_abs hm' hd' hD,hn,mul_one]

theorem Form.short_basis {d M : ℝ} (h : Form d G P) (hm : 0 < M)
    (hi : |(T.det:ℝ)| = M) :
    ∃ N : BasisMap ℤ, Unimod N ∧ |((T.comp N).det:ℝ)| = M ∧
      4*Q d P (T.comp N).p (T.comp N).u ≤ 5*area d M := by
  have ha : 0 < area d M := mul_pos (delta_pos h.ne) hm
  have hdet := h.frame_det hi
  have hn : (frame d P T).det ≠ 0 := abs_pos.mp (by rwa [hdet])
  obtain ⟨N,hu,_,hg⟩ := gauss_exists _ hn
  have he : |(N.det:ℝ)| = 1 := by
    rcases hu with e | e <;> rw [e] <;> norm_num
  have hi' : |((T.comp N).det:ℝ)| = M := by
    rw [BasisMap.det_comp,Int.cast_mul,abs_mul,hi,he,mul_one]
  refine ⟨N,hu,hi',?_⟩
  have hl := length_bound hg
  have hc : frame d P (T.comp N) = (frame d P T).comp N.real :=
    BasisMap.real_comp _ _ _
  rw [← hc] at hl
  have hd := h.frame_det hi'
  have hs : (frame d P (T.comp N)).det^2 = area d M ^2 := by rw [← hd,sq_abs]
  rw [hs] at hl
  exact ShortBasis.short_of_length ha.le hl

/-- Integer tests used for the squared determinant, K and the short first column. -/
theorem Form.checked_grid (h : Form d G P)
    (hm : 0 < M) (hi : |T.det| = M) (hg : 0 < g) (he : g*M = m)
    (hl : 25*g^4 ≤ |d| * M^2) (hk : 25*(K*g)^4 ≤ 16*(|d| * M^2))
    (hs : TestZ d (G.eval T.p T.u) (G.H T.p T.u) (25*(|d| * M^2))) :
    Grid d P T M m g ∧ 5*(K:ℝ)^2*(g:ℝ)^2 ≤ 4*area d M := by
  have ha : 0 < area d M := mul_pos (delta_pos h.ne) (by exact_mod_cast hm)
  have hd : area d M ^ 2 = ((|d| * M^2:ℤ):ℝ) := by
    rw [area_sq]
    norm_cast
  have hz : (5*area d M)^2 = ((25*(|d| * M^2):ℤ):ℝ) := by
    rw [mul_pow,hd]
    norm_cast
  refine ⟨⟨by exact_mod_cast hm,by exact_mod_cast hi,by exact_mod_cast hg,
    by exact_mod_cast he,?_,?_⟩,?_⟩
  · apply (sq_le_sq₀ (by positivity) ha.le).mp
    rw [mul_pow,hd,← pow_mul]
    norm_num
    exact_mod_cast hl
  · exact (h.leq_int T.p T.u (by positivity) hz).mpr hs
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hc : 25*((K:ℝ)*g)^4 ≤ 16*area d M^2 := by rw [hd]; exact_mod_cast hk
    linarith only [hc]

end
end SFC3.Scaled
