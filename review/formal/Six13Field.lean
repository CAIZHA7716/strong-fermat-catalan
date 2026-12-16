import RootSystemXField
import Six13Base

/-! A single Galois hull suffices for either sign of C. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

namespace FC.Fibre.Six13.Roots
variable (a B C : ℕ)

theorem exists_root : Nonempty (Root ℂ a B C) := by
  obtain ⟨z,hz⟩ := Project24.Roots.exists_zeta
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (if a^2+C=B then -(C:ℂ) else (C:ℂ)) (by decide : 0<2)
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq ((a:ℂ)+w) (by decide : 0<3)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((a:ℂ)-w) (by decide : 0<3)
  exact ⟨⟨z,w,l,r,hz,hw,hl,hr⟩⟩

def point : Root ℂ a B C := Classical.choice (exists_root a B C)

def entries : Fin 4 → ℂ :=
  ![(point a B C).z,(point a B C).y,(point a B C).L,(point a B C).R]

theorem integral : ∀ i, IsIntegral ℚ (entries a B C i) := by
  let r := point a B C
  have hy : IsIntegral ℚ r.y := by
    apply IsIntegral.of_pow (by decide : 0<2)
    rw [r.hy]
    split
    · exact (isIntegral_natCast _).neg
    · exact isIntegral_natCast _
  have ha : IsIntegral ℚ (a:ℂ) := isIntegral_natCast _
  intro i
  fin_cases i
  · exact Radicals.zeta r.hz
  · exact hy
  · change IsIntegral ℚ r.L
    apply IsIntegral.of_pow (by decide : 0<3)
    rw [r.hl]
    exact ha.add hy
  · change IsIntegral ℚ r.R
    apply IsIntegral.of_pow (by decide : 0<3)
    rw [r.hr]
    exact ha.sub hy

abbrev field := Radicals.field (entries a B C)
abbrev anchor := Radicals.anchor (entries a B C)
abbrev value := Radicals.lift (entries a B C) (integral a B C)

def canonical : Root (field a B C) a B C where
  z := value a B C 0
  y := value a B C 1
  L := value a B C 2
  R := value a B C 3
  hz := by
    apply (anchor a B C).injective
    rw [map_add,map_add,map_pow,map_one,map_zero]
    exact (point a B C).hz
  hy := by
    apply (anchor a B C).injective
    rw [map_pow,apply_ite (anchor a B C),map_neg,map_natCast]
    exact (point a B C).hy
  hl := by
    apply (anchor a B C).injective
    rw [map_pow,map_add,map_natCast]
    exact (point a B C).hl
  hr := by
    apply (anchor a B C).injective
    rw [map_pow,map_sub,map_natCast]
    exact (point a B C).hr

end FC.Fibre.Six13.Roots
#print axioms FC.Fibre.Six13.Roots.canonical
