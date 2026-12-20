import Representative

/-! Finiteness of the entire list for fixed d, without searching the list. -/
namespace SFC3

structure Candidate (d : ℤ) (G : Cubic ℤ) : Prop where
  delta : G.delta = 4*d
  boundA : 27*G.A^4 ≤ 256*|d|
  boundU : 3*G.U^2 ≤ 4*|d|
  window : Window G

theorem Representative.candidate {a b d m : ℤ} {G : Cubic ℤ}
    (h : Representative a b d m G) : Candidate d G :=
  ⟨h.delta,h.boundA,h.boundU,h.window⟩

namespace Candidate
variable {d : ℤ} {G : Cubic ℤ}

private theorem small (x : ℤ) : |x| ≤ x^2+1 := by
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (x+1),sq_nonneg (x-1),sq_nonneg x]

/-- Coarse bounds used for finiteness only. -/
theorem box (h : Candidate d G) :
    let R := 256*|d|+2
    |G.A| ≤ R ∧ |G.B| ≤ R ∧ |G.C| ≤ R^2 + 2*R ∧ |G.J| ≤ 4*R^3+4*|d| *R^2+1 := by
  let R := 256*|d|+2
  have hr : 0 ≤ R := by unfold R; positivity
  have ha : |G.A| ≤ R := by
    unfold R
    linarith only [h.boundA,small G.A,small (G.A^2),le_abs_self (G.A^2),sq_nonneg (G.A^2)]
  have hu : |G.U|+1 ≤ R := by
    unfold R
    linarith only [h.boundU,small G.U,sq_nonneg G.U,abs_nonneg d]
  have hb : |G.B| ≤ R := by
    rcases h.window with ⟨hz,_,_,_⟩ | ⟨_,h₁,h₂⟩
    · simp only [Cubic.U,hz,zero_mul,sub_zero] at hu
      linarith only [hu,small G.B,le_abs_self (G.B^2)]
    · exact abs_le.mpr (by constructor <;> linarith [le_abs_self G.A])
  have hc : |G.C| ≤ R^2 + 2*R := by
    rcases h.window with ⟨_,_,hc,hcb⟩ | ⟨hp,_,_⟩
    · rw [abs_of_nonneg hc]
      linarith [le_abs_self G.B,sq_nonneg R]
    · have hv : |G.C| ≤ |G.A*G.C| := by
        rw [abs_mul,abs_of_pos hp]
        exact le_mul_of_one_le_left (abs_nonneg _) (by omega)
      have he : G.A*G.C = G.B^2-G.U := by unfold Cubic.U;ring
      rw [he] at hv
      have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hs
      have hh' := abs_sub_le_iff.mpr (show G.B^2 - G.U ≤ R^2+2*R ∧
        G.U - G.B^2 ≤ R^2+2*R from by
          constructor <;> linarith [le_abs_self G.U,neg_le_abs G.U,sq_nonneg G.B,sq_nonneg R])
      exact hv.trans hh'
  refine ⟨ha,hb,hc,(small _).trans ?_⟩
  have h₁ := pow_le_pow_left₀ (abs_nonneg G.U) (show |G.U| ≤ R by omega) 3
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 2) (abs_nonneg d)
  rw [sq_abs] at h₂
  rw [← abs_pow] at h₁
  rw [G.syzygy,h.delta]
  linarith only [h₁,h₂,le_abs_self (G.U^3),
    mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg G.A)]

def key (G : Cubic ℤ) := (G.A,G.B,G.C,G.J)

theorem unique {F : Cubic ℤ} (h : Candidate d F) (g : Candidate d G)
    (he : key F = key G) : F = G := by
  obtain ⟨A,B,C,D⟩ := F
  obtain ⟨A',B',C',D'⟩ := G
  simp only [key,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,hj⟩ := he
  suffices D = D' by rw [this]
  by_cases hz : A = 0
  · have hb : 0 < B := by
      rcases h.window with ⟨_,hb,_,_⟩|⟨ha,_⟩
      · exact hb
      · exact False.elim ((ne_of_gt ha) hz)
    have e := (Cubic.zero_factor h.delta hz).symm.trans (Cubic.zero_factor g.delta hz)
    apply mul_left_cancel₀ (show 4*B^3 ≠ 0 by positivity)
    dsimp only at e
    linear_combination e
  · simp only [Cubic.J] at hj
    apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    linear_combination hj

end Candidate

theorem finite_candidates (d : ℤ) : {G | Candidate d G}.Finite := by
  let R := 256*|d|+2
  let I (n : ℤ) := Set.Icc (-n) n
  have hi (n) : (I n).Finite := Set.finite_Icc _ _
  have hb := (hi R).prod ((hi R).prod ((hi (R^2+2*R)).prod (hi (4*R^3+4*|d| *R^2+1))))
  apply Set.Finite.of_finite_image (f := Candidate.key) _ (fun _ hf _ hg he => Candidate.unique hf hg he)
  apply hb.subset
  rintro _ ⟨G,hG,rfl⟩
  obtain ⟨ha,hb,hc,hj⟩ := Candidate.box hG
  exact ⟨abs_le.mp ha,abs_le.mp hb,abs_le.mp hc,abs_le.mp hj⟩

/-- A single finite list for d covers every (a,b,m) under the stated hypotheses. -/
theorem finite_cover (d : ℤ) (hd : d ≠ 0) :
    ∃ L : Finset (Cubic ℤ), (∀ G, G ∈ L ↔ Candidate d G) ∧
      ∀ a b m : ℤ, 0 < m → a^2+b^3 = d*m^2 → Int.gcd b m = 1 →
        ∃ G ∈ L, Representative a b d m G := by
  classical
  let h := finite_candidates d
  refine ⟨h.toFinset,fun G => h.mem_toFinset,?_⟩
  intro a b m hm eq cop
  obtain ⟨G,hG⟩ := integer_representative hm hd eq cop
  exact ⟨G,h.mem_toFinset.mpr hG.candidate,hG⟩

end SFC3
