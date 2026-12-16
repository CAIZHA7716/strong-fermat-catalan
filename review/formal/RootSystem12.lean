import GaloisHull
import Jets12

/-! The negative reciprocal involution gives the second six labels
from the first six. The field is fixed by a rational polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Project12.Roots
open Jet Infinity12 Polynomial
variable {K : Type} [Field K] {j : ℚ}

def polynomial (j : ℚ) : Polynomial ℚ :=
  (X^2+X+1)*((X^6-1)^2-4*Polynomial.C j*X^6)

theorem polynomial_ne (j : ℚ) : polynomial j≠0 := by
  intro he
  have h := congrArg (eval (0:ℚ)) he
  norm_num [polynomial] at h

abbrev extension (j : ℚ) := hull (polynomial j)

theorem member {x : ℂ} (h : x^2+x+1=0 ∨ root (j:ℂ) x) : x∈extension j := by
  apply hull.mem _ (polynomial_ne j)
  simp only [polynomial,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,aeval_X,
    aeval_C,mul_eq_zero,sub_eq_zero]
  rw [show (algebraMap ℚ ℂ) j=(j:ℂ) by simp]
  exact h

structure Table (K : Type) [Field K] (j : ℚ) where
  z : K
  hz : z^2+z+1=0
  u : K
  hu : root (j:K) u

theorem exists_table (j : ℚ) : Nonempty (Table (extension j) j) := by
  obtain ⟨z,hz⟩ := Project24.Roots.exists_zeta
  obtain ⟨u,hu⟩ := root12 (j:ℂ)
  let a : extension j := ⟨z,member (Or.inl hz)⟩
  let b : extension j := ⟨u,member (Or.inr hu)⟩
  let φ : extension j →+* ℂ := (extension j).val.toRingHom
  have he : φ a=z := rfl
  have hf : φ b=u := rfl
  refine ⟨⟨a,?_,b,?_⟩⟩
  · apply φ.injective
    simpa only [map_pow,map_add,map_one,map_zero,he] using hz
  · unfold root
    apply φ.injective
    simpa only [Mark.fiber12,map_pow,map_sub,map_mul,map_one,map_ofNat,map_ratCast,hf] using hu

def table (j : ℚ) : Table (extension j) j := Classical.choice (exists_table j)

namespace Table
variable (t : Table K j)

def idx : Fin 6 ≃ PairIdx 3 := Fintype.equivOfCardEq (by simp [PairIdx])
def first (i : Fin 6) := Project24.Roots.label t.z t.u (idx i)
def points (i : PairIdx 6) := if i.1 then -(t.first i.2)⁻¹ else t.first i.2

theorem hzeta : Eisen t.z (t.z^2) := eisen t.hz

theorem power (i : Fin 6) : t.first i ^ 6 = t.u ^ 6 :=
  Project24.Roots.sixth t.hz _ _

theorem orbit : Orbit j t.points := by
  apply orbit_neg_inv
  · intro i
    change (t.first i^6-1)^2=4*(j:K)*t.first i^6
    rw [t.power]
    exact t.hu
  · intro i
    rfl

theorem opposed : Opposed t.points := by
  intro i
  change (-(t.first i)⁻¹)^3= -((t.first i)^3)⁻¹
  rw [← inv_pow]
  ring

end Table
end FC.Fibre.Project12.Roots
#print axioms FC.Fibre.Project12.Roots.exists_table
#print axioms FC.Fibre.Project12.Roots.Table.orbit
#print axioms FC.Fibre.Project12.Roots.Table.opposed
