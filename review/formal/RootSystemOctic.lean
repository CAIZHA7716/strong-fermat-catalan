import GaloisHull
import OcticJetChoices
import NumberFieldFinite

/-! Realize any specified octic root and i in the same splitting field.
The rotations and inversions of the eight marks are already defined
there. Use the actual finite and archimedean places of this field. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Octic.Roots
open Spectral Mark Polynomial
variable {B z : ℕ} {U : ℂ}

def polynomial (B z : ℕ) : Polynomial ℚ :=
  (X^2+1)*((z:Polynomial ℚ)^4*(X^4-1)^2+(B:Polynomial ℚ)*(4*X^4))

theorem nonzero (hz : 0<z) : polynomial B z≠0 := by
  intro h
  have he := congrArg (eval (0:ℚ)) h
  norm_num [polynomial,hz.ne'] at he

def field (B z : ℕ) := (hull (polynomial B z)).toSubfield
instance nf (B z : ℕ) : NumberField (field B z) := hull.nf _
instance normal (B z : ℕ) : IsGalois ℚ (field B z) := hull.normal _

theorem i_mem (hz : 0<z) : Complex.I∈field B z := by
  apply hull.mem _ (nonzero hz)
  rw [polynomial,map_mul,map_add,map_pow,map_one,aeval_X,pow_two,Complex.I_mul_I,
    neg_add_cancel,zero_mul]

theorem root_mem (hz : 0<z) (hu : Fiber8 U B (z^4)) : U∈field B z := by
  apply hull.mem _ (nonzero hz)
  rw [polynomial,map_mul]
  apply mul_eq_zero_of_right
  unfold Fiber8 at hu
  rw [Nat.cast_pow,neg_mul] at hu
  simp only [map_mul,map_pow,map_add,map_sub,map_natCast,map_ofNat,map_one,aeval_X]
  exact eq_neg_iff_add_eq_zero.mp hu

def anchor (B z : ℕ) : field B z →+* ℂ := (field B z).subtype

def canonical (hz : 0<z) (hu : Fiber8 U B (z^4)) : Root (field B z) B z where
  i := ⟨Complex.I,i_mem hz⟩
  U := ⟨U,root_mem hz hu⟩
  hi := by
    apply (anchor B z).injective
    rw [map_pow,map_neg,map_one]
    exact Gauss.i_sq
  hf := by
    apply (anchor B z).injective
    simp only [map_mul,map_pow,map_sub,map_natCast,map_one,map_ofNat,map_neg]
    unfold Fiber8 at hu
    rw [Nat.cast_pow] at hu
    exact hu

def system (hz : 0<z) (hu : Fiber8 U B (z^4)) : ChoiceData (field B z) B z U where
  r := canonical hz hu
  p := Finite.places (field B z) B (z^4)
  anchor := anchor B z
  link := ⟨rfl,rfl⟩

def OnRoots (hz : 0<z) (hu : Fiber8 U B (z^4)) :=
  ∀ i, ((canonical hz hu).mark hz i).available (Finite.places (field B z) B (z^4))

def Source : Prop := ∀ x z y n : ℕ, 7≤n → ∀ h : Input x z (y^n),
  Sums.all8 (y^n) (z^4) → ∀ U, ∀ hu : Fiber8 U (y^n) (z^4), OnRoots h.hz hu

theorem realize (src : Source) : Octic.ChoiceSource := by
  intro x z y n hn h hall U hu
  exact ⟨field (y^n) z,system h.hz hu,src x z y n hn h hall U hu⟩

theorem read (src : Source) : Sums.Source8 := Octic.readChoice (realize src)

end FC.Fibre.Octic.Roots
#print axioms FC.Fibre.Octic.Roots.canonical
#print axioms FC.Fibre.Octic.Roots.system
#print axioms FC.Fibre.Octic.Roots.read
