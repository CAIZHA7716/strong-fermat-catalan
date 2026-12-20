import Bounds
import Mathlib.Order.Northcott
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Round

/-! Minimization on the extendable columns only. -/
namespace SFC3
noncomputable section

def Unimod (M : BasisMap ℤ) := M.det = 1 ∨ M.det = -1

theorem Unimod.comp {M N : BasisMap ℤ} (h : Unimod M) (g : Unimod N) :
    Unimod (M.comp N) := by
  unfold Unimod
  rw [BasisMap.det_comp]
  rcases h with e|e <;> rcases g with f|f <;> rw [e,f] <;> norm_num

theorem BasisMap.real_comp (P : BasisMap ℝ) (M N : BasisMap ℤ) :
    P.comp (M.comp N).real = (P.comp M.real).comp N.real := by
  simp only [comp,real,fst,snd]
  push_cast
  congr 1 <;> ring

theorem BasisMap.det_real_ne {P : BasisMap ℝ} {M : BasisMap ℤ} (hp : P.det ≠ 0)
    (hm : Unimod M) : (P.comp M.real).det ≠ 0 := by
  rw [det_comp]
  apply mul_ne_zero hp
  have e : M.real.det = (M.det : ℝ) := by simp [real,det]
  rcases hm with h|h <;> rw [e,h] <;> norm_num

namespace Normal
variable (P : BasisMap ℝ)

def normSq (z : ℤ × ℤ) := (P.fst z.1 z.2)^2 + (P.snd z.1 z.2)^2
def Shortest (M : BasisMap ℤ) : Prop :=
  ∀ N : BasisMap ℤ, Unimod N → normSq P (M.p,M.u) ≤ normSq P (N.p,N.u)

theorem norm_lower (z : ℤ × ℤ) :
    ((z.1:ℝ)^2+(z.2:ℝ)^2)*P.det^2 ≤
    (P.p^2+P.u^2+P.q^2+P.v^2)*normSq P z := by
  have h := sq_nonneg (P.q*P.fst z.1 z.2 + P.v*P.snd z.1 z.2)
  have k := sq_nonneg (P.p*P.fst z.1 z.2 + P.u*P.snd z.1 z.2)
  unfold normSq BasisMap.det
  unfold BasisMap.fst BasisMap.snd at *
  linarith only [h,k]

theorem finite_columns (hp : P.det ≠ 0) (B : ℝ) :
    {z | normSq P z ≤ B}.Finite := by
  let R := (P.p^2+P.u^2+P.q^2+P.v^2)*B / P.det^2
  let I := Set.Icc ⌈-R-1⌉ ⌊R+1⌋
  have hi : I.Finite := Set.finite_Icc _ _
  have box (n : ℤ) (h : (n:ℝ)^2 ≤ R) : n ∈ I := by
    constructor
    · apply Int.ceil_le.mpr
      linarith only [h,sq_nonneg ((n:ℝ)+1/2)]
    · apply Int.le_floor.mpr
      linarith only [h,sq_nonneg ((n:ℝ)-1/2)]
  apply (hi.prod hi).subset
  intro z hz
  have h : (z.1:ℝ)^2+(z.2:ℝ)^2 ≤ R := by
    apply (le_div_iff₀ (sq_pos_of_ne_zero hp)).mpr
    exact (norm_lower P z).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  exact ⟨box _ (by linarith only [h,sq_nonneg (z.2:ℝ)]),
         box _ (by linarith only [h,sq_nonneg (z.1:ℝ)])⟩

theorem shortest_exists (hp : P.det ≠ 0) : ∃ M, Unimod M ∧ Shortest P M := by
  let S : Set (ℤ × ℤ) := {z | ∃ M : BasisMap ℤ, Unimod M ∧ (M.p,M.u) = z}
  have hs : S.Nonempty := ⟨(1,0), ⟨1,0,0,1⟩, Or.inl (by decide), rfl⟩
  have : Northcott (normSq P) := ⟨finite_columns P hp⟩
  obtain ⟨z,⟨M,hM,rfl⟩,hz⟩ := Northcott.exists_min_image (normSq P) S hs
  exact ⟨M,hM,fun N hN => hz _ ⟨N,hN,rfl⟩⟩

end Normal
end
end SFC3
