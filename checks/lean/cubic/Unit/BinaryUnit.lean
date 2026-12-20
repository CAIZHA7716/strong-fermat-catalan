import ReduceUnit
import ModThree

namespace SFC3.UnitCase
open Triple

theorem unit_linear {z : Triple} (hn : z.norm = 1) (hc : z.c = 0) :
    z = 1 ∨ z = u := by
  obtain ⟨r,hr⟩ := root_exists
  rcases unit_powers hr hn with ⟨n,rfl⟩|⟨n,rfl⟩
  · rcases power_u hc with rfl|rfl <;> simp
  · cases n with
    | zero => simp
    | succ n => exact False.elim ((power_v_pos n).2.2.ne' hc)

theorem binary_unit {x y : ℤ} :
    x^3+2*y^3 = 1 ↔ (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 1) := by
  constructor
  · intro h
    have hn : (⟨x,y,0⟩ : Triple).norm = 1 := by simpa [Triple.norm] using h
    simpa only [one_def,u,Triple.mk.injEq,and_true] using unit_linear hn rfl
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

end SFC3.UnitCase
