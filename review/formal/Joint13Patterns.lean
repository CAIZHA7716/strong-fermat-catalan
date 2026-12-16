import Joint13Pair

/-! Locate the break points in the half-open frequency decomposition.
The formulas below are the sums of the actual balanced readings. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Thirteen
open FC.Positive Set
variable {q : ℕ} {z : ℝ} {M : Pattern}

def score (t : Template q) (M : Pattern) (x : ℚ) :=
  (∑ j ∈ Finset.range M.1,t.shift M 0 j x) +
    (∑ j ∈ Finset.range M.2.1,t.shift M 1 j x)/(q:ℝ) +
    (∑ j ∈ Finset.range M.2.2,t.shift M 2 j x)/(q:ℝ)^2

theorem work_eq (t : Template q) (he : pattern u q z=M) (x : ℚ) :
    (t.column u).work z x=score t M x := by
  have hl (k : ℕ) (hk : k≤2) :
      (t.column u).layers z k x=∑ j ∈ Finset.range (arity M k), t.shift M k j x := by
    rw [Column.layers,← arity_eq u q z hk,he]
    exact Finset.sum_congr rfl fun j _ => by rw [t.rat,he]
  rw [Column.work,hl 0 (by decide),hl 1 (by decide),hl 2 (by decide)]
  rfl

private theorem one_left (hl : 1≤z) (hr : z<22/15) : Zero.orderAt u z=1 := by
  norm_num [Zero.orderAt,u,hl,hr,not_le_of_gt hr,show ¬53/15≤z by linarith]

private theorem two (hl : 22/15≤z) (hr : z<53/15) : Zero.orderAt u z=2 := by
  norm_num [Zero.orderAt,u,hl,hr,not_lt_of_ge hl,not_le_of_gt hr]

private theorem one_right (hl : 53/15≤z) (hr : z<5) : Zero.orderAt u z=1 := by
  norm_num [Zero.orderAt,u,hl,hr,not_lt_of_ge hl,show ¬z<22/15 by linarith]

private theorem absent (hl : 5≤z) : Zero.orderAt u z=0 := outside supported (Or.inr hl)

theorem dyadic121 (hz : z∈Ico (1:ℝ) (5/4)) : pattern u (2:ℕ) z=(1,2,1) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨one_left hl (by linarith),two (by linarith) (by linarith),
    one_right (by linarith) (by linarith)⟩

theorem dyadic120 (hz : z∈Ico (5/4:ℝ) (22/15)) : pattern u (2:ℕ) z=(1,2,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨one_left (by linarith) hr,two (by linarith) (by linarith),absent (by linarith)⟩

theorem dyadic220 (hz : z∈Ico (22/15:ℝ) (53/30)) : pattern u (2:ℕ) z=(2,2,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨two hl (by linarith),two (by linarith) (by linarith),absent (by linarith)⟩

theorem dyadic210 (hz : z∈Ico (53/30:ℝ) 2) : pattern u (2:ℕ) z=(2,1,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨two (by linarith) (by linarith),one_right (by linarith) (by linarith),
    absent (by linarith)⟩

theorem triadic120 (hz : z∈Ico (1:ℝ) (53/45)) : pattern u (3:ℕ) z=(1,2,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨one_left hl (by linarith),two (by linarith) (by linarith),absent (by linarith)⟩

theorem triadic110 (hz : z∈Ico (53/45:ℝ) (22/15)) : pattern u (3:ℕ) z=(1,1,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨one_left (by linarith) hr,one_right (by linarith) (by linarith),
    absent (by linarith)⟩

theorem triadic210 (hz : z∈Ico (22/15:ℝ) (5/3)) : pattern u (3:ℕ) z=(2,1,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨two hl (by linarith),one_right (by linarith) (by linarith),absent (by linarith)⟩

theorem triadic200 (hz : z∈Ico (5/3:ℝ) 3) : pattern u (3:ℕ) z=(2,0,0) := by
  obtain ⟨hl,hr⟩ := hz
  norm_num [pattern]
  exact ⟨two (by linarith) (by linarith),absent (by linarith),absent (by linarith)⟩

end FC.Thirteen
#print axioms FC.Thirteen.work_eq
#print axioms FC.Thirteen.dyadic121
#print axioms FC.Thirteen.triadic200
