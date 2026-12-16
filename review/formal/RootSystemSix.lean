import GaloisHull
import SpectralSix

/-! A simultaneous Galois field for the square root, the two
cubic coordinates and the Eisenstein coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.Six.Roots
open Jet Polynomial
variable {a B N : ℕ}

def polynomial (a N : ℕ) : Polynomial ℚ :=
  (X^2+X+1)*(X^2-(N:Polynomial ℚ))*((X^3-(a:Polynomial ℚ))^2-(N:Polynomial ℚ))

theorem polynomial_ne (h : Input a B N) : polynomial a N≠0 := by
  have hc : (N:ℚ)≠0 := by exact_mod_cast h.hp.2.2.1.ne'
  have ha : (a:ℚ)^2≠N := by
    have ht : a^2≠N := by have := h.hp.2.1;rcases h.he with hh|hh <;> omega
    exact_mod_cast ht
  intro he
  have hv := congrArg (eval (0:ℚ)) he
  norm_num [polynomial,hc,sub_eq_zero,ha] at hv

abbrev extension (a N : ℕ) := hull (polynomial a N)

theorem member (hp : Input a B N) {x : ℂ}
    (h : (x^2+x+1=0 ∨ x^2=N) ∨ (x^3-a)^2=N) : x∈extension a N := by
  apply hull.mem _ (polynomial_ne hp)
  simp only [polynomial,map_mul,map_add,map_sub,map_pow,map_one,map_natCast,aeval_X,
    mul_eq_zero,sub_eq_zero]
  exact h

theorem exists_root (hp : Input a B N) : Nonempty (Root (extension a N) a N) := by
  obtain ⟨z,hz⟩ := Project24.Roots.exists_zeta
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (N:ℂ) (by decide : 0<2)
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq ((a:ℂ)+w) (by decide : 0<3)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((a:ℂ)-w) (by decide : 0<3)
  let ζ : extension a N := ⟨z,member hp (Or.inl (Or.inl hz))⟩
  let y : extension a N := ⟨w,member hp (Or.inl (Or.inr hw))⟩
  let L : extension a N := ⟨l,member hp (Or.inr (by rw [hl,add_sub_cancel_left,hw]))⟩
  let R : extension a N := ⟨r,member hp (Or.inr (by rw [hr,sub_right_comm,sub_self,zero_sub,neg_sq,hw]))⟩
  let φ : extension a N →+* ℂ := (extension a N).val.toRingHom
  have ez : φ ζ=z := rfl
  have ey : φ y=w := rfl
  have el : φ L=l := rfl
  have er : φ R=r := rfl
  refine ⟨⟨ζ,y,L,R,?_,?_,?_,?_⟩⟩
  · apply φ.injective
    rw [map_add,map_add,map_pow,map_one,map_zero,ez,hz]
  · apply φ.injective
    rw [map_pow,map_natCast,ey,hw]
  · apply φ.injective
    rw [map_pow,map_add,map_natCast,ey,el,hl]
  · apply φ.injective
    rw [map_pow,map_sub,map_natCast,ey,er,hr]

def subfield (a N : ℕ) : Subfield ℂ := (extension a N).toSubfield
instance numberSubfield (a N : ℕ) : NumberField (subfield a N) := hull.nf _
instance galoisSubfield (a N : ℕ) : IsGalois ℚ (subfield a N) := hull.normal _

def canonical (hp : Input a B N) : Root (subfield a N) a N :=
  Classical.choice (exists_root hp)

theorem realize (hp : Input a B N) (s : Spectral.PlacesData (subfield a N) N B)
    (h : OnRoot s (canonical hp)) : Realization a B N :=
  ⟨_,s,canonical hp,h⟩

end FC.Fibre.Six.Roots
#print axioms FC.Fibre.Six.Roots.exists_root
#print axioms FC.Fibre.Six.Roots.galoisSubfield
#print axioms FC.Fibre.Six.Roots.realize
