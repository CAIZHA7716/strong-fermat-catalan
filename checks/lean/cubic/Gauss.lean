import Minimum

namespace SFC3.Normal
noncomputable section
/-- Nearest-integer remainder with ties allowed, for either sign of a. -/
theorem near (a b : ℝ) (ha : a ≠ 0) : ∃ k : ℤ, |2*(b-k*a)| ≤ |a| := by
  refine ⟨round (b/a), ?_⟩
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (b/a)) (abs_nonneg a)
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ ha] at h
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith only [h]


def firstSq (Q : BasisMap ℝ) := Q.p^2 + Q.u^2

theorem firstSq_pos {Q : BasisMap ℝ} (h : Q.det ≠ 0) : 0 < firstSq Q := by
  by_contra! hn
  unfold firstSq at hn
  have hp : Q.p = 0 := by nlinarith [sq_nonneg Q.u]
  have hu : Q.u = 0 := by nlinarith [sq_nonneg Q.p]
  exact h (by simp [BasisMap.det,hp,hu])

theorem firstSq_comp (P : BasisMap ℝ) (M : BasisMap ℤ) :
    firstSq (P.comp M.real) = normSq P (M.p,M.u) := rfl

theorem ordered {P : BasisMap ℝ} {M : BasisMap ℤ} (hm : Unimod M) (hs : Shortest P M) :
    let Q := P.comp M.real
    firstSq Q ≤ Q.q^2+Q.v^2 := by
  let S : BasisMap ℤ := ⟨0,1,1,0⟩
  have h := hs _ (hm.comp (show Unimod S from Or.inr (by norm_num [S,BasisMap.det])))
  rw [← firstSq_comp, ← firstSq_comp, BasisMap.real_comp] at h
  simpa [firstSq, S, BasisMap.comp, BasisMap.real, BasisMap.fst, BasisMap.snd] using h

theorem gauss_exists (P : BasisMap ℝ) (hp : P.det ≠ 0) :
    ∃ M : BasisMap ℤ, Unimod M ∧ Shortest P M ∧ GaussReduced (P.comp M.real) := by
  obtain ⟨M,hM,hmin⟩ := shortest_exists P hp
  let Q := P.comp M.real
  have hpos := firstSq_pos (BasisMap.det_real_ne hp hM)
  obtain ⟨k,hk⟩ := near (firstSq Q) (Q.p*Q.q+Q.u*Q.v) hpos.ne'
  let S : BasisMap ℤ := ⟨1,-k,0,1⟩
  have hS : Unimod S := Or.inl (by simp [S,BasisMap.det])
  have hN := hM.comp hS
  have hs : Shortest P (M.comp S) := by
    intro N h
    simpa [BasisMap.comp, BasisMap.fst, BasisMap.snd,S] using hmin N h
  refine ⟨_,hN,hs,ordered hN hs,?_⟩
  rw [BasisMap.real_comp]
  have h := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs,sq_abs] at h
  change 4*((Q.comp S.real).p*(Q.comp S.real).q +
    (Q.comp S.real).u*(Q.comp S.real).v)^2 ≤
    ((Q.comp S.real).p^2+(Q.comp S.real).u^2)^2
  simp [BasisMap.comp,BasisMap.real,BasisMap.fst,BasisMap.snd,S]
  unfold firstSq at h
  linarith only [h]

end
end SFC3.Normal
