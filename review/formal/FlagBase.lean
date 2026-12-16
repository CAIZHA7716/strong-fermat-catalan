import RationalPlace
import JetPoly
import Chart

/-! The six integral horizontal and vertical charts. A Boolean selects
a short or a long flag, not a choice of a root at every frequency. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z x ω : K} {l : Bool} {a b h : ℝ} {q : ℕ}

def eps (l : Bool) : K := if l then -1 else 1

def XDir (A B k y : K) := A≠0 ∧ y*A=k*A-B
def YDir (A B k y : K) := B≠0 ∧ y*B=k*B-A

def Flag (z x : K) (l : Bool) (y : K) :=
  let A := 1-x
  let B := z-z^2*x
  if l then YDir A B (-2) y ∨ XDir A B 1 y ∨ XDir A B (-2) y
  else YDir A B 0 y ∨ XDir A B (-1) y ∨ XDir A B 0 y

def feeAt (b : ℝ) (l : Bool) : ℝ := if l then 0 else b/2

theorem eps_val (v : Val K) (l : Bool) : Eqv v (eps l) 0 := by
  cases l
  · exact val_one v
  · exact (val_one v).neg

theorem eps_diff (j : Lift v E) (l : Bool) : Diff j (eps l) 0 := by
  cases l
  · exact diff_one j
  · exact (diff_one j).neg (val_one v).ge le_rfl

theorem eps_cube (l : Bool) : (eps l:K)^3=eps l := by cases l <;> norm_num [eps]

theorem root3_cases (hz : z^2+z+1=0) (hw : ω^3=eps l) :
    ω=eps l ∨ ω=eps l*z ∨ ω=eps l*z^2 := by
  have h : (ω-eps l)*(ω-eps l*z)*(ω-eps l*z^2)=0 := by
    cases l
    · change ω^3=1 at hw
      simp only [eps,Bool.false_eq_true,ite_false,one_mul]
      linear_combination hw + (ω-1)*(z-1-ω)*hz
    · change ω^3= -1 at hw
      simp only [eps,ite_true,neg_mul,one_mul]
      linear_combination hw + (ω+1)*(z-1+ω)*hz
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using h

theorem root_unit (v : Val K) (hw : ω^3=eps l) : Eqv v ω 0 := by
  have h : Eqv v (ω^3) 0 := by rw [hw];exact eps_val v _
  simpa only [zero_div] using h.root (by decide)

theorem third_gap (s : Scale v a b) (hz : z^2+z+1=0) :
    Eqv v (1-z) (b/2) ∧ Eqv v (1-z^2) (b/2) := by
  have h := eisen hz
  have hd : Eqv v (z-z^2) (b/2) := h.rho s
  have h₁ := hd.div (cube_unit v h.left)
  have h₂ := hd.neg.div (cube_unit v h.right)
  rw [show z-z^2=(1-z)*z by ring,mul_div_cancel_right₀ _ (cube_unit v h.left).ne,sub_zero] at h₁
  rw [show -(z-z^2)=(1-z^2)*z^2 by linear_combination z*h.left,
    mul_div_cancel_right₀ _ (cube_unit v h.right).ne,sub_zero] at h₂
  exact ⟨h₁,h₂⟩

variable [CharZero K]

theorem root_diff (j : Lift v E) (hv : Normal v q) (hq : q.Prime)
    (hz : z^2+z+1=0) (hw : ω^3=eps l) :
    Diff j ω (-((if q=3 then (1:ℝ) else 0)/2)) := by
  have s := normal_at hv
  have e := eisen hz
  by_cases hq' : q=3
  · subst q
    have r := rational_law j hv hq
    have h0 : -(1/2:ℝ)≤0 := by norm_num
    rw [ite_eq_left rfl]
    rcases root3_cases hz hw with h|h|h
    · rw [h];exact (eps_diff j l).down h0
    · rw [h];exact ((eps_diff j l).down h0).mul (cube_third s e.flip r)
        (eps_val v l).ge (cube_unit v e.left).ge h0
    · rw [h];exact ((eps_diff j l).down h0).mul (cube_third s e r)
        (eps_val v l).ge (cube_unit v e.right).ge h0
  rw [ite_eq_right hq',zero_div,neg_zero]
  have hn : Eqv v ((3:ℕ):K) 0 := by
    have h := s.three
    rw [ite_eq_right hq'] at h
    simpa using h
  have h : Log j (ω^3) 0 := by
    rw [hw];simpa only [sub_zero] using (eps_diff j l).log (eps_val v l)
  have hu := root_unit v hw
  simpa only [zero_add,sub_zero] using (h.root hu.ne hn le_rfl).diff hu.ge

end FC.Jet
#print axioms FC.Jet.root_diff
