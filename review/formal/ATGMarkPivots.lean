import ATGMarkShear
import ATGMarkBottom

/-! A proof of the simultaneous layers lemma by induction on the full set of images, including attainability of each pivot. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix Finset

namespace Joint
variable {E : Type} [Field E] {e : ℕ} {v : Val E}

def Pivots (v : Val E) (S : Set (V e E)) (x : ℝ) :=
  ∃ a : Fin e → ℝ, (∀ i,IsLeast (values v S i) (a i)) ∧ x=∑ i,a i

theorem Pivots.unique {S : Set (V e E)} {x y : ℝ}
    (hx : Pivots v S x) (hy : Pivots v S y) : x=y := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact sum_congr rfl (fun i _ => (ha i).unique (hb i))

theorem prepend {M : Sq (e+1) E} (h : ∀ j : Fin e,M 0 j.succ=0)
    {a b : ℝ} (ha : Eqv v (M 0 0) a) (hb : Pivots v (image v (bottom M)) b) :
    Pivots v (image v M) (a+b) := by
  obtain ⟨f,hf,rfl⟩ := hb
  refine ⟨Fin.cons a f,?_,by rw [Fin.sum_univ_succ];simp⟩
  intro i
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero];exact head_values h ha
  | succ i => rw [Fin.cons_succ,tail_values h ha.ne];exact hf i

theorem pivots {M : Sq e E} {x : ℝ} (h : Eqv v M.det x) :
    Pivots v (image v M) x := by
  induction e generalizing x with
  | zero =>
    have h0 : x=0 := h.unique (by simp [Eqv])
    exact ⟨fun _ => 0,fun i => Fin.elim0 i,by simp [h0]⟩
  | succ e ih =>
    obtain ⟨σ,hσ,hmin⟩ := first_pivot v M h.ne
    obtain ⟨L,him,hd,h₀,hl⟩ := zeroRow (M.submatrix id σ) hσ hmin
    have hv : Eqv v L.det x := by rw [Eqv,hd,perm_det];exact h
    have hn := hv.ne
    rw [bottom_det hl] at hn
    obtain ⟨a,ha⟩ := Jet.finite v h₀
    obtain ⟨b,hb⟩ := Jet.finite v (right_ne_zero_of_mul hn)
    have he : x=a+b := hv.unique (by rw [bottom_det hl];exact ha.mul hb)
    rw [he,←perm_image v M σ,←him]
    exact prepend hl ha (ih hb)

end Joint

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Joint.Pivots.unique
#print axioms FC.Fibre.ATG.H.Power.Joint.pivots
