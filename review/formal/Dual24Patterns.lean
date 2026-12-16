import Dual24Profile
import Joint13

/-! Slot patterns for the new profile. No slot above 4 is read. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Thirteen.Dual
open FC.Positive Set

variable {q : ℕ} {z : ℝ} {M : Pattern}

theorem work_eq (t : Template q) (he : pattern spectrum q z=M) (x : ℚ) :
    (t.column spectrum).work z x=score t M x := by
  have hl (k : ℕ) (hk : k≤2) :
      (t.column spectrum).layers z k x=∑ j ∈ Finset.range (arity M k), t.shift M k j x := by
    rw [Column.layers,← arity_eq spectrum q z hk,he]
    exact Finset.sum_congr rfl fun j _ => by rw [t.rat,he]
  rw [Column.work,hl 0 (by decide),hl 1 (by decide),hl 2 (by decide)]
  rfl

private theorem one_left (hl : 1≤z) (hr : z<11/10) : Zero.orderAt spectrum z=1 := by
  norm_num [Zero.orderAt,spectrum,hl,hr,not_le_of_gt hr,show ¬11/4≤z by linarith]

private theorem two (hl : 11/10≤z) (hr : z<11/4) : Zero.orderAt spectrum z=2 := by
  norm_num [Zero.orderAt,spectrum,hl,hr,not_lt_of_ge hl,not_le_of_gt hr]

private theorem one_right (hl : 11/4≤z) (hr : z<4) : Zero.orderAt spectrum z=1 := by
  norm_num [Zero.orderAt,spectrum,hl,hr,not_lt_of_ge hl,show ¬z<11/10 by linarith]

private theorem absent (hl : 4≤z) : Zero.orderAt spectrum z=0 := by
  norm_num [Zero.orderAt,spectrum,not_lt_of_ge hl,show ¬z<11/4 by linarith,
    show ¬z<11/10 by linarith]

theorem at_zero (t : Template q) (hq : 2 ≤ q) (hz : z∈Ico (1:ℝ) q) (hm : pattern spectrum q z=M) :
    (t.column spectrum).value 0 z=score t M 0 := by
  rw [(t.column spectrum).value_eq Dual.supported (by exact_mod_cast hq) hz,zero_mul]
  simpa only [Rat.cast_zero,Column.work] using Dual.work_eq t hm 0

theorem pattern2120 (hz : z∈Ico (1:ℝ) (11/10)) :
    pattern spectrum (2:ℕ) z=(1,2,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨one_left (by linarith) (by linarith),
    two (by linarith) (by linarith),
    absent (by linarith)⟩

theorem pattern2220 (hz : z∈Ico (11/10:ℝ) (11/8)) :
    pattern spectrum (2:ℕ) z=(2,2,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨two (by linarith) (by linarith),
    two (by linarith) (by linarith),
    absent (by linarith)⟩

theorem pattern2210 (hz : z∈Ico (11/8:ℝ) (2)) :
    pattern spectrum (2:ℕ) z=(2,1,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨two (by linarith) (by linarith),
    one_right (by linarith) (by linarith),
    absent (by linarith)⟩

theorem pattern3110 (hz : z∈Ico (1:ℝ) (11/10)) :
    pattern spectrum (3:ℕ) z=(1,1,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨one_left (by linarith) (by linarith),
    one_right (by linarith) (by linarith),
    absent (by linarith)⟩

theorem pattern3210 (hz : z∈Ico (11/10:ℝ) (4/3)) :
    pattern spectrum (3:ℕ) z=(2,1,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨two (by linarith) (by linarith),
    one_right (by linarith) (by linarith),
    absent (by linarith)⟩

theorem pattern3200 (hz : z∈Ico (4/3:ℝ) (11/4)) :
    pattern spectrum (3:ℕ) z=(2,0,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨two (by linarith) (by linarith),
    absent (by linarith),
    absent (by linarith)⟩

theorem pattern3100 (hz : z∈Ico (11/4:ℝ) (3)) :
    pattern spectrum (3:ℕ) z=(1,0,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨one_right (by linarith) (by linarith),
    absent (by linarith),
    absent (by linarith)⟩

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.at_zero
#print axioms FC.Thirteen.Dual.pattern2120
#print axioms FC.Thirteen.Dual.pattern3100
