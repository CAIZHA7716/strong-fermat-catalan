import RootSystemXField
import GaussianBridgeJetChoices
import NumberFieldFinite

/-! One rational Galois subfield of the complex numbers containing the
given Gaussian mark and the true complex unit i. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Gauss.Roots
open Spectral Complex
variable {x y z : ℕ} (P : Point x z)
  (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)

def entries : Fin 5 → ℂ := ![I,P.ζ,P.r,P.l,P.m]

include hp he in
theorem integral : ∀ i, IsIntegral ℚ (entries P i) := by
  have hi : IsIntegral ℚ I := Radicals.square i_sq
  have hz : IsIntegral ℚ ((z:ℂ)^3) := (isIntegral_natCast _).pow _
  have hx : IsIntegral ℚ (I*x) := hi.mul (isIntegral_natCast _)
  have hr : IsIntegral ℚ P.r := by
    apply IsIntegral.of_pow (by decide : 0<2)
    rw [(eq_div_iff (C_ne hp he)).mpr (show P.r^2*C x z I= -B x z I from P.hf)]
    exact Radicals.div (hz.add hx).neg (hz.sub hx)
  have h₁ : IsIntegral ℚ (1:ℂ) := isIntegral_one
  intro i
  fin_cases i
  · exact hi
  · exact Radicals.zeta P.hz.1
  · exact hr
  · change IsIntegral ℚ P.l
    apply IsIntegral.of_pow (by decide : 0<3)
    rw [P.hl]
    exact h₁.add hr
  · change IsIntegral ℚ P.m
    apply IsIntegral.of_pow (by decide : 0<3)
    rw [P.hm]
    exact h₁.sub hr

abbrev field := Radicals.field (entries P)
abbrev anchor := Radicals.anchor (entries P)
abbrev value := Radicals.lift (entries P) (integral P hp he)

def canonical : Frame (field P) x z where
  ι := value P hp he 0
  ζ := value P hp he 1
  r := value P hp he 2
  l := value P hp he 3
  m := value P hp he 4
  hi := by
    apply (anchor P).injective
    rw [map_pow,map_neg,map_one]
    exact i_sq
  hz := by
    apply (anchor P).injective
    rw [map_add,map_add,map_pow,map_one,map_zero]
    exact P.hz.1
  hf := by
    apply (anchor P).injective
    simp only [B,C,map_mul,map_pow,map_natCast,map_add,map_sub,map_neg]
    exact P.hf
  hl := by
    apply (anchor P).injective
    rw [map_pow,map_add,map_one]
    exact P.hl
  hm := by
    apply (anchor P).injective
    rw [map_pow,map_sub,map_one]
    exact P.hm

theorem link :
    let f := canonical P hp he
    anchor P f.ι=I ∧ anchor P f.ζ=P.ζ ∧ anchor P f.r=P.r ∧
      anchor P f.l=P.l ∧ anchor P f.m=P.m :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end FC.Fibre.Gauss.Roots
#print axioms FC.Fibre.Gauss.Roots.canonical
#print axioms FC.Fibre.Gauss.Roots.link
