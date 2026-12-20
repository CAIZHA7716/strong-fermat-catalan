import FromRepresentative

namespace SFC3.Complete
open Normal Scaled

/-- Recover the real standard form directly from the four coefficients. -/
theorem leading_frame {F : Cubic ℝ} {d : ℝ} (hd : d ≠ 0) (ha : F.A ≠ 0)
    (hδ : F.delta = 4*d) :
    ∃ W : BasisMap ℝ, F = (standard d).change W ∧ |W.det| = t d := by
  let a := -F.J / 2
  let b := -F.U
  have eq : a^2+b^3 = d*F.A^2 := by
    unfold a b
    have h := F.syzygy
    rw [hδ] at h
    linarith only [h]
  obtain ⟨ρ,hr⟩ := root_exists a b
  refine ⟨P d F.A F.B ρ b,Cubic.ext_real ?_,P_abs ha hd (star_ne ha hd eq hr) _⟩
  intro x y
  rw [← P_formula ha hd eq hr]
  apply (eq_div_iff (pow_ne_zero 2 ha)).mpr
  unfold source a b Cubic.eval Cubic.J Cubic.U
  ring

theorem target_frame {G : Cubic ℤ} {d z w : ℤ} (hd : d ≠ 0) (hδ : G.delta = 4*d)
    (hc : Int.gcd z w = 1) (hz : G.eval z w ≠ 0) :
    ∃ W : BasisMap ℝ, Form d G W := by
  obtain ⟨i,j,hij⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hc
  let A : BasisMap ℝ := ⟨z,-(j:ℝ),w,i⟩
  let C : BasisMap ℝ := ⟨i,j,-(w:ℝ),z⟩
  have he : (i:ℝ)*z+(j:ℝ)*w = 1 := by exact_mod_cast hij
  have hA : A.det = 1 := by unfold A BasisMap.det; dsimp; linarith only [he]
  have hC : C.det = 1 := by simp [C,BasisMap.det,he,sub_eq_add_neg]
  have ha : (G.real.change A).A ≠ 0 := by
    change G.real.eval z w ≠ 0
    rw [cast_eval]
    exact_mod_cast hz
  have hr : G.real.delta = (G.delta:ℝ) := by
    simp [Cubic.delta,Cubic.real,Cubic.U,Cubic.V,Cubic.W]
  have ht : (G.real.change A).delta = 4*(d:ℝ) := by
    rw [Cubic.delta_change,hA,hr,hδ]; norm_num
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨W,hW,hw⟩ := leading_frame hd' ha ht
  refine ⟨W.comp C,hd',?_,?_⟩
  · rw [← Cubic.change_comp,← hW,Cubic.change_comp]
    apply Cubic.ext_real
    intro x y
    rw [Cubic.eval_change]
    congr 1
    · simp only [BasisMap.comp,BasisMap.fst,BasisMap.snd,A,C]
      linear_combination -x*he
    · simp only [BasisMap.comp,BasisMap.fst,BasisMap.snd,A,C]
      linear_combination -y*he
  · rw [BasisMap.det_comp,hC,mul_one,hw]

end SFC3.Complete
