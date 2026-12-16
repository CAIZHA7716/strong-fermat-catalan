import RootSystem12

/-! The hypothesis that the three integral entries are positive rules
out both collisions, j=0 and j=-1. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.Project12.Roots
open Jet Infinity12
variable {K : Type} [Field K] [CharZero K] {j : ℚ} {A B N : ℕ}

def Regular (j : ℚ) : Prop := j≠0 ∧ j+1≠0

theorem regular (h : Primitive A B N) (hr : Ratio12 A B N j) : Regular j := by
  have ha : (0:ℚ)<A := by exact_mod_cast h.1
  have hb : (0:ℚ)<B := by exact_mod_cast h.2.1
  have hn : (0:ℚ)<N := by exact_mod_cast h.2.2.1
  exact ⟨abs_pos.mp (hr.1.symm ▸ div_pos hb hn),abs_pos.mp (hr.2.symm ▸ div_pos ha hn)⟩

namespace Table
variable (t : Table K j)

theorem inverse_off (h : Regular j) : t.u^6 * t.u^6 ≠ 1 := by
  have hu := t.hu
  unfold root at hu
  intro hx
  have hd : (t.u^6-1)*(t.u^6+1)=0 := by linear_combination hx
  rcases mul_eq_zero.mp hd with e|e
  · have h₀ : (j:K)≠0 := by exact_mod_cast h.1
    rw [sub_eq_zero.mp e] at hu
    norm_num [h₀] at hu
  · have h₁ : (j:K)+1≠0 := by exact_mod_cast h.2
    rw [eq_neg_of_add_eq_zero_left e] at hu
    apply h₁
    linear_combination hu/4

theorem different (h : Regular j) (i k : Fin 6) : t.first i≠ -(t.first k)⁻¹ := by
  intro e
  apply t.inverse_off h
  have eq := congrArg (fun x => x^6) e
  change t.first i^6=(-(t.first k)⁻¹)^6 at eq
  rw [t.power,show (-(t.first k)⁻¹)^6=((t.first k)⁻¹)^6 by ring,inv_pow,t.power] at eq
  calc
    t.u^6 * t.u^6 = (t.u^6)⁻¹*t.u^6 := congrArg (fun y => y*t.u^6) eq
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ (root_ne t.hu))

theorem injective (h : Regular j) : Function.Injective t.points := by
  have hf : Function.Injective t.first :=
    (Project24.Roots.label_injective t.hz (root_ne t.hu)).comp idx.injective
  rintro ⟨_|_,i⟩ ⟨_|_,k⟩ he
  · exact Prod.ext rfl (hf he)
  · exact (t.different h i k he).elim
  · exact (t.different h k i he.symm).elim
  · exact Prod.ext rfl (hf (inv_injective (neg_injective he)))

theorem distinct_marks (h : Regular j) {i k : PairIdx 6} (hne : i≠k) :
    (1-t.points i)*(t.z-t.z^2*t.points k) ≠ (1-t.points k)*(t.z-t.z^2*t.points i) := by
  have hz : t.z-t.z^2≠0 := by
    intro he
    have ht := t.hzeta.det
    rw [he] at ht
    norm_num at ht
  intro he
  apply mul_ne_zero hz (sub_ne_zero.mpr ((t.injective h).ne hne.symm))
  linear_combination he

end Table
end FC.Fibre.Project12.Roots
#print axioms FC.Fibre.Project12.Roots.regular
#print axioms FC.Fibre.Project12.Roots.Table.distinct_marks
