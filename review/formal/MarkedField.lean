import MarkedChoice
import SignedApplication

/-! One selection in a finite Galois field at a general supported
profile. All chosen indices have the actual chart comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FC.Fibre.Marked
open Jet Spectral


variable {K I : Type} [Field K] [NumberField K]
    {T : ATG.Atlas K} {z : K} (B N : ℕ) (X : I → K) (M : ℕ → Choice.Menu)

variable (Ξ : Gain.Profile)

theorem localData (hl : ATG.Local.Presented T) :
    LocalData (Finite.places K B N) z (z^2) X M Ξ (ATG.evaluate T Ξ) := by
  intro q hq l hl'
  obtain ⟨E,inst,j,A,ringA,domA,p,hr⟩ := hl q hq l hl'
  have hv := ATG.Local.prime_value hq j
  refine ⟨E,inst,j,?_⟩
  intro i a ha
  obtain ⟨r,hY,hD,ht⟩ := hr (Choice.chart a) (Choice.integral ha).1
  refine Reading.of_chart hq hv hY hD ht ?_
  have hlog : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  unfold Choice.normed ATG.evaluate ATG.value
  rw [mul_div_mul_right _ _ hlog.ne']

theorem compare (supported : Positive.Supported Ξ) (hz : z^2+z+1=0) (hg : ATG.globalLaw T) :
    Comparison (Finite.places K B N) z (z^2) X Ξ M (fun _ => False) (ATG.evaluate T Ξ) := by
  let r := affine hz X
  let s := Finite.places K B N
  have sp := ATG.globalEisen r B N 1 M (fun _ => False) (fun _ => one_ne_zero) supported hg
  intro i hi pick ha
  have hh : Tail.Irrational (affine hz X).z ((affine hz X).U i) := by
    rw [affine_u]
    exact hi
  rw [← affine_whole s hz X i]
  apply sp i hh pick
  apply (affine hz X).permit s M (fun _ => False) (fun _ => one_ne_zero)
  unfold EisenRows.allowedAt
  rw [affine_u]
  exact ha


theorem obtain_selected {L : Subfield ℂ} [NumberField L] [IsGalois ℚ L] {z : L}
    (X : I → L) (hs : Positive.Supported Ξ) (h : ATG.Geometric)
    (hz : z^2+z+1=0) (pair : Eisen z (z^2)) (hf : ∀ q, Choice.FiniteMenu (M q)) :
    ∃ raw, Selected (Finite.places L B N) z (z^2) X M Ξ raw := by
  obtain ⟨T,hl,hg⟩ := h L
  exact select _ _ _ X M hs pair hf (localData B N X M Ξ hl)
    (compare B N X M Ξ hs hz (hg.globalLaw hl))

end FC.Fibre.Marked
#print axioms FC.Fibre.Marked.obtain_selected
