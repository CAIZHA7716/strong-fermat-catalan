import ATGFrame

/-! Both choices of metric, written with the actual homogeneous
coordinates of the mark. The global statement no longer mentions a
cover or its set of exceptional primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.ATG
open Jet Spectral
variable {K I : Type} [Field K] {X Y y : K} {u S : ℝ}

theorem hexDirection (P : Gain.Profile) (h : Choice.Coordinates X Y y u S) :
    direction .hex P X Y y u S := by
  obtain ⟨a,b,hab,ht,hp,he⟩ := h
  exact ⟨a,b,hab,ht,hp,he P⟩

theorem euclidDirection (P : Gain.Profile) (h : Octic.Coordinates X Y y S) (u : ℝ) :
    direction .euclid P X Y y u S := by
  obtain ⟨a,b,hab,ht,hp,he⟩ := h
  have hh : line .euclid a=Octic.lineHeight a := by
    simp [line,metricLog,Octic.lineHeight,Complex.norm_intCast]
  exact ⟨a,b,hab,ht,hp,by rw [hh,he P]⟩

variable [NumberField K]
theorem hexNonrational (r : EisenRows K I) (i : I) (hr : r.R i≠0)
    (h : Tail.Irrational r.z (r.U i)) : nonrational (r.X i) (r.Y i) := by
  rintro φ ⟨a,b,hab,he⟩
  apply h φ
  refine ⟨a,b,hab,?_⟩
  have hR : φ (r.R i)≠0 := fun h => hr (φ.injective (h.trans (map_zero φ).symm))
  rw [EisenRows.X,EisenRows.Y,map_sub,map_mul,map_mul,map_pow,map_sub] at he
  rw [EisenRows.U,map_div₀]
  field_simp
  linear_combination he

theorem hexHeight (r : EisenRows K I) (i : I) (B N A : ℕ) :
    r.whole (Finite.withExtra K B N A) i = height .hex (r.X i) (r.Y i) := by
  have he (φ : K →+* ℂ) :
      Real.log (Gauss.ellipsoid (φ r.z) (φ (r.L i)) (φ (r.R i)))/2 =
      metricLog .hex (φ (r.X i)) (φ (r.Y i)) := by
    rw [metricLog,Infinity24.log_applied]
    simp only [EisenRows.X,EisenRows.Y,Gauss.ellipsoid,Infinity24.rowSq,
      map_sub,map_mul,map_pow]
  unfold EisenRows.whole
  simp_rw [he]
  exact congrArg (fun x => x - Tail.sumAll (Finite.withExtra K B N A).p
    (r.row (Finite.withExtra K B N A) i))
    (Arch.mean K (fun φ => metricLog .hex (φ (r.X i)) (φ (r.Y i))))

theorem euclidHeight {B z : ℕ} (r : Octic.Root K B z) (A : ℕ) :
    r.whole (Finite.withExtra K B (z^4) A) = height .euclid r.X r.Y := by
  exact congrArg (fun x => x - Tail.sumAll (Finite.withExtra K B (z^4) A).p
    (r.row (Finite.withExtra K B (z^4) A))) (Arch.mean K (fun φ => r.infinity φ))

end FC.Fibre.ATG
#print axioms FC.Fibre.ATG.hexNonrational
#print axioms FC.Fibre.ATG.hexHeight
#print axioms FC.Fibre.ATG.euclidHeight
