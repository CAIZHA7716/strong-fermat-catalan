import RootSystemXField
import DJetChoices
import NumberFieldFinite

/-! The single D mark and its actual rational prime fibers. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.D.Roots
open Spectral
variable (B C : ℕ)

def point : D.Root ℂ B C := Classical.choice (root_exists B C)

def entries : Fin 5 → ℂ :=
  ![(point B C).z,(point B C).b,(point B C).c,(point B C).L,(point B C).R]

theorem integral : ∀ i, IsIntegral ℚ (entries B C i) := by
  let r := point B C
  have hb : IsIntegral ℚ r.b := by
    apply IsIntegral.of_pow (by decide : 0<2)
    rw [r.hb]
    exact isIntegral_natCast _
  have hc : IsIntegral ℚ r.c := by
    apply IsIntegral.of_pow (by decide : 0<2)
    rw [r.hc]
    exact isIntegral_natCast _
  intro i
  fin_cases i
  · exact Radicals.zeta r.hz
  · exact hb
  · exact hc
  · change IsIntegral ℚ r.L
    apply IsIntegral.of_pow (by decide : 0<3)
    rw [r.hl]
    exact hc.add hb
  · change IsIntegral ℚ r.R
    apply IsIntegral.of_pow (by decide : 0<3)
    rw [r.hr]
    exact hc.sub hb

abbrev field := Radicals.field (entries B C)
abbrev anchor := Radicals.anchor (entries B C)
abbrev value := Radicals.lift (entries B C) (integral B C)

def canonical : D.Root (field B C) B C where
  z := value B C 0
  b := value B C 1
  c := value B C 2
  L := value B C 3
  R := value B C 4
  hz := by
    apply (anchor B C).injective
    rw [map_add,map_add,map_pow,map_one,map_zero]
    exact (point B C).hz
  hb := by
    apply (anchor B C).injective
    rw [map_pow,map_natCast]
    exact (point B C).hb
  hc := by
    apply (anchor B C).injective
    rw [map_pow,map_natCast]
    exact (point B C).hc
  hl := by
    apply (anchor B C).injective
    rw [map_pow,map_add]
    exact (point B C).hl
  hr := by
    apply (anchor B C).injective
    rw [map_pow,map_sub]
    exact (point B C).hr

def OnRoots (A B C : ℕ) :=
  (canonical B C).available (Finite.withExtra (field B C) B C A)

def Source : Prop := ∀ A B C, D.Input A B C → A<C → OnRoots A B C

theorem realize (src : Source) : D.ChoiceSource := by
  intro A B C h ha
  exact ⟨field B C,canonical B C,Finite.withExtra _ _ _ _,Finite.extra _ _ _ _,src A B C h ha⟩

theorem read (src : Source) : Cubic.SourceD := D.readChoice (realize src)

end FC.Fibre.D.Roots
#print axioms FC.Fibre.D.Roots.canonical
#print axioms FC.Fibre.D.Roots.read
