import RootSystemGaussAction

/-! The ideal action transported through the actual enumeration. The
indices form an involution on every finite prime fiber, with unchanged
mass. These assertions hold on the whole enumeration, not only S. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Spectral.Finite
open NumberField
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K]
  (g : 𝓞 K ≃ₐ[ℤ] 𝓞 K) (q t : ℕ)

def reindex :=
  ((enumeration K (rational q)).symm (g • prime K (rational q) t)).val

theorem reindex_mem : reindex g q t∈above K q :=
  Finset.mem_range.mpr ((enumeration K (rational q)).symm (g • prime K (rational q) t)).isLt

theorem prime_reindex : prime K (rational q) (reindex g q t) = g • prime K (rational q) t := by
  rw [reindex,prime_fin,Equiv.apply_symm_apply]

theorem reindex_involutive (h : g*g=1) (ht : t∈above K q) :
    reindex g q (reindex g q t)=t := by
  let i : Fin (Fintype.card (Over K (rational q))) := ⟨t,Finset.mem_range.mp ht⟩
  have he : prime K (rational q) t=enumeration K (rational q) i := prime_fin K _ i
  rw [reindex,prime_reindex,←mul_smul,h,one_smul,he,Equiv.symm_apply_apply]

theorem reindex_mass : weight K q (reindex g q t)=weight K q t := by
  rw [weight,prime_reindex,mass_smul]
  rfl

def rotate (σ : Gal(K/ℚ)) := reindex (galRestrict ℤ ℚ K (𝓞 K) σ)

theorem rotate_mem (σ : Gal(K/ℚ)) : rotate σ q t∈above K q :=
  reindex_mem _ q t

theorem rotate_involutive (σ : Gal(K/ℚ)) (h : σ*σ=1) (ht : t∈above K q) :
    rotate σ q (rotate σ q t)=t :=
  reindex_involutive _ q t (by rw [←map_mul,h,map_one]) ht

theorem rotate_mass (σ : Gal(K/ℚ)) : weight K q (rotate σ q t)=weight K q t :=
  reindex_mass _ q t

theorem rotate_value (σ : Gal(K/ℚ)) (a : K) :
    val K q (rotate σ q t) (σ a)=val K q t a := by
  rw [val,rotate,prime_reindex,translate]
  rfl

end FC.Fibre.Spectral.Finite
#print axioms FC.Fibre.Spectral.Finite.rotate_involutive
#print axioms FC.Fibre.Spectral.Finite.rotate_mass
#print axioms FC.Fibre.Spectral.Finite.rotate_value
