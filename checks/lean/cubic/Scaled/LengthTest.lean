import Scaling

namespace SFC3.Scaled
noncomputable section

variable {d l h q r : ℝ} {G : Cubic ℤ} {P : BasisMap ℝ}

theorem cutoff_abs (hl : 0 ≤ l) (h : ℝ) : 16*h^2 ≤ l^2 ↔ 4*|h| ≤ l := by
  rw [← sq_le_sq₀ (by positivity : 0 ≤ 4*|h|) hl,mul_pow,sq_abs]
  norm_num

theorem cutoff_square (hl : 0 ≤ l) (hc : 16*h^2 ≤ l^2) (r : ℝ) :
    (r ≤ 0 ∨ 256*r^2 ≤ l^2*(l^2-12*h^2)^2) ↔ 16*r ≤ l*(l^2-12*h^2) := by
  have hs := mul_nonneg hl (show 0 ≤ l^2-12*h^2 by linarith [sq_nonneg h])
  rcases le_or_gt r 0 with hr|hr
  · exact iff_of_true (Or.inl hr) (by linarith)
  · rw [or_iff_right hr.not_ge,← sq_le_sq₀ (by positivity : 0 ≤ 16*r) hs,mul_pow,mul_pow]
    norm_num

/-- Arithmetic right-hand side of basis.py leq_Q with B the squared limit. -/
def Test (d f h B : ℝ) : Prop :=
  16*h^2 ≤ B ∧ (d < 0 ∨ h^3+2*d*f^2 ≤ 0 ∨
    256*(h^3+2*d*f^2)^2 ≤ B*(B-12*h^2)^2)

theorem Form.leq (z : Form d G P) (x y : ℝ) (hl : 0 ≤ l) :
    4*Q d P x y ≤ l ↔ Test d (G.real.eval x y) (G.real.H x y) (l^2) := by
  let H := G.real.H x y
  have ha : |H| ≤ Q d P x y := z.abs_H x y
  have hab := cutoff_abs hl H
  unfold Test
  rcases lt_or_gt_of_ne z.ne with hd|hd
  · rw [z.negative hd,or_iff_left_of_imp (fun _ => hd),and_iff_left hd]
    have hn : 0 ≤ H := (abs_nonneg _).trans (ha.trans_eq (z.negative hd x y))
    rw [abs_of_nonneg hn] at hab
    exact hab.symm
  · have he := z.positive hd x y
    rw [abs_of_pos hd] at he
    rw [or_iff_right hd.not_gt]
    by_cases hc : 16*H^2 ≤ l^2
    · rw [and_iff_right hc,cutoff_square hl hc]
      have ht : |H| ≤ l/4 := by linarith only [hab.mp hc]
      have hm := (phi_mono H).le_iff_le (show Q d P x y ∈ Set.Ici |H| from ha)
        (show l/4 ∈ Set.Ici |H| from ht)
      unfold H at hm
      unfold phi at hm he
      constructor
      · intro hh
        linarith only [he,hm.mpr (by linarith only [hh])]
      · intro hh
        linarith only [hm.mp (by linarith only [hh,he])]
    · have hbad := mt hab.mpr hc
      exact iff_of_false (by unfold H at *; linarith only [ha,hbad]) (fun h => hc h.1)

/-- The strict test is meaningful also at k = 0, as a product inequality. -/
theorem Form.strict_upper (z : Form d G P) (x y : ℝ) {k n : ℝ} (hk : 0 ≤ k) :
    k*Q d P x y < n ↔
      |k*G.real.H x y| < n ∧
      (d < 0 ∨ 2*d*(G.real.eval x y)^2*k^3 < phi (k*G.real.H x y) n) := by
  have hb := mul_le_mul_of_nonneg_left (z.abs_H x y) hk
  rw [abs_mul,abs_of_nonneg hk]
  rcases lt_or_gt_of_ne z.ne with hd|hd
  · have he := z.negative hd x y
    have hn := (abs_nonneg _).trans ((z.abs_H x y).trans_eq he)
    rw [abs_of_nonneg hn,he]
    simp [hd]
  · rw [or_iff_right hd.not_gt]
    have he := z.positive hd x y
    rw [abs_of_pos hd] at he
    have eq : phi (k*G.real.H x y) (k*Q d P x y) = 2*d*(G.real.eval x y)^2*k^3 := by
      unfold phi at *
      linear_combination k^3*he
    rw [← eq]
    have hm : k*Q d P x y ∈ Set.Ici |k*G.real.H x y| := by
      rw [Set.mem_Ici,abs_mul,abs_of_nonneg hk]
      exact hb
    have aux (hn : k*|G.real.H x y| < n) : n ∈ Set.Ici |k*G.real.H x y| := by
      rw [Set.mem_Ici,abs_mul,abs_of_nonneg hk]
      exact hn.le
    exact ⟨fun h => ⟨hb.trans_lt h,phi_mono _ hm (aux (hb.trans_lt h)) h⟩,
      fun h => ((phi_mono _).lt_iff_lt hm (aux h.1)).mp h.2⟩

def TestZ (d f h B : ℤ) : Prop :=
  16*h^2 ≤ B ∧ (d < 0 ∨ h^3+2*d*f^2 ≤ 0 ∨
    256*(h^3+2*d*f^2)^2 ≤ B*(B-12*h^2)^2)

theorem Form.leq_int {d B : ℤ} (z : Form d G P) (x y : ℤ)
    (hl : 0 ≤ l) (he : l^2 = (B:ℝ)) :
    4*Q d P x y ≤ l ↔ TestZ d (G.eval x y) (G.H x y) B := by
  rw [z.leq _ _ hl,he,cast_eval,cast_H]
  unfold Test TestZ
  norm_cast

theorem Form.strict_upper_int {d k n : ℤ} (z : Form d G P) (x y : ℤ) (hk : 0 ≤ k) :
    (k:ℝ)*Q d P x y < n ↔
      |k*G.H x y| < n ∧ (d < 0 ∨
        2*d*(G.eval x y)^2*k^3 < (n-k*G.H x y)*(2*n+k*G.H x y)^2) := by
  rw [z.strict_upper _ _ (by exact_mod_cast hk : (0:ℝ) ≤ k),cast_eval,cast_H]
  unfold phi
  norm_cast

end
end SFC3.Scaled
