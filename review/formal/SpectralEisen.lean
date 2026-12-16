import XJetChoiceBase

/-! The affine normalization (L,R)=(U,1) gives the same integral
basis conditions, charges and height as the homogeneous statement. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Spectral
open Jet
variable {K I : Type} [Field K] {z : K} {B N : ℕ}

def affine (hz : z^2+z+1=0) (X : I → K) : EisenRows K I :=
  ⟨z,X,fun _ => 1,hz⟩

variable (s : PlacesData K B N) (hz : z^2+z+1=0) (X : I → K)
  (P : Gain.Profile) (M : ℕ → Choice.Menu) (extra : ℕ → Prop)

theorem affine_u : (affine hz X).U=X := by
  funext i
  simp [affine,EisenRows.U]

theorem affine_whole (i : I) :
    (affine hz X).whole s i=height s z (z^2) X i := by
  have he : (affine hz X).row s i = fun q l => bottom (s.v q l) z (z^2) (X i) := by
    funext q l
    simp only [EisenRows.row,EisenRows.X,EisenRows.Y,affine,mul_one,bottom]
  rw [EisenRows.whole,he]
  simp only [affine,height,arch,Gauss.ellipsoid,Infinity24.atEmb,Infinity24.rowSq,
    map_one,mul_one,map_sub,map_mul,map_pow]

theorem from_homogeneous [CharZero K]
    (h : (affine hz X).source s P M extra) :
    Source s z (z^2) X P M extra := by
  obtain ⟨value,loc,sp⟩ := h
  rw [affine_u] at loc
  refine ⟨value,loc,?_⟩
  intro i hi pick ha
  have hh : Tail.Irrational (affine hz X).z ((affine hz X).U i) := by
    rw [affine_u]
    exact hi
  rw [← affine_whole s hz X i]
  apply sp i hh pick
  apply (affine hz X).permit s M extra (fun _ => one_ne_zero)
  unfold EisenRows.allowedAt
  rw [affine_u]
  exact ha

end FC.Fibre.Spectral
#print axioms FC.Fibre.Spectral.affine_whole
#print axioms FC.Fibre.Spectral.from_homogeneous
