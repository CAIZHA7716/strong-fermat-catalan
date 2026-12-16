import RootSystem24Quartic

/-! One root per block and one primitive cube root yield all
twenty-four labels. The sign involution is built into the labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Project24.Roots
open Jet
variable {K : Type} [Field K] {z u : K}

def label (z u : K) (k : PairIdx 3) := eps k.1 * z^k.2.val * u

theorem cube (hz : z^2+z+1=0) (u : K) (k : PairIdx 3) :
    (label z u k)^3=eps k.1 * u^3 := by
  rw [label,mul_pow,mul_pow,eps_cube,← pow_mul,mul_comm k.2.val,pow_mul,
    (eisen hz).left,one_pow,mul_one]

theorem sixth (hz : z^2+z+1=0) (u : K) (k : PairIdx 3) :
    (label z u k)^6=u^6 := by
  rw [show 6=3*2 by decide,pow_mul,cube hz,mul_pow,pow_mul u]
  cases k.1 <;> norm_num [eps]

variable [CharZero K]

theorem phase_injective (hz : z^2+z+1=0) :
    Function.Injective (fun k : Fin 3 => z^k.val) := by
  have hn : z≠1 := by intro e;norm_num [e] at hz
  have h₃ := (eisen hz).left
  have h₀ : z≠0 := by intro e;norm_num [e] at h₃
  have h₂ : z^2≠1 := by
    intro he
    rw [pow_succ,he,one_mul] at h₃
    exact hn h₃
  have h₁ : z^2≠z := by
    intro he
    exact hn (mul_left_cancel₀ h₀ (by rw [← pow_two,he,mul_one]))
  intro i k
  fin_cases i <;> fin_cases k <;> simp [hn,hn.symm,h₂,h₂.symm,h₁,h₁.symm]

theorem label_injective (hz : z^2+z+1=0) (hu : u≠0) : Function.Injective (label z u) := by
  rintro ⟨r,i⟩ ⟨s,k⟩ he
  have hh := congrArg (fun y : K => y^3) he
  rw [cube hz,cube hz] at hh
  have hd := mul_right_cancel₀ (pow_ne_zero 3 hu) hh
  have hrs : r=s := by cases r <;> cases s <;> norm_num [eps] at hd <;> rfl
  subst s
  have hn : (eps r:K)≠0 := by cases r <;> norm_num [eps]
  have hik := phase_injective hz
    (show z^i.val=z^k.val from mul_left_cancel₀ hn (mul_right_cancel₀ hu he))
  rw [hik]

structure Table (K : Type) [Field K] (j : ℚ) where
  z : K
  hz : z^2+z+1=0
  U : Fin 4 → K
  factors : Factors (j:K) (fun i => (U i)^6)

namespace Table
variable {j : ℚ} (s : Table K j)

def W (i : Fin 4) := (s.U i)^6
def X (i : Fin 4) := label s.z (s.U i)
def coord (i : Quad) : K := s.X i.1 i.2

omit [CharZero K] in
theorem pair : Eisen s.z (s.z^2) := eisen s.hz

omit [CharZero K] in
theorem split : Split4 (j:K) s.X s.W := ⟨fun i k => sixth s.hz (s.U i) k,s.factors⟩

omit [CharZero K] in
theorem paired : Paired s.X := by
  intro i k
  simp only [X,cube s.hz,eps,ite_true,Bool.false_eq_true,ite_false,neg_one_mul,one_mul]

theorem nonzero (i : Fin 4) : s.U i≠0 := by
  intro he
  exact (s.factors.ne_zero i) (by rw [he];norm_num)

theorem injective (h₀ : j≠0) (h₁ : j≠1) : Function.Injective s.coord := by
  have hi : Function.Injective s.W := distinct (by exact_mod_cast h₀ : (j:K)≠0)
    (by exact_mod_cast h₁) s.factors
  rintro ⟨i,r⟩ ⟨k,t⟩ he
  change s.X i r=s.X k t at he
  have hik : i=k := hi (by rw [← s.split.six i r,← s.split.six k t,he])
  subst k
  have ht := label_injective s.hz (s.nonzero i) he
  rw [ht]

theorem distinct_marks (h₀ : j≠0) (h₁ : j≠1) {i k : Quad} (h : i≠k) :
    (1-s.coord i)*(s.z-s.z^2*s.coord k) ≠ (1-s.coord k)*(s.z-s.z^2*s.coord i) := by
  have hz : s.z-s.z^2≠0 := by
    intro he
    have ht := s.pair.det
    rw [he] at ht
    norm_num at ht
  intro he
  apply mul_ne_zero hz (sub_ne_zero.mpr ((s.injective h₀ h₁).ne h.symm))
  linear_combination he

end Table
end FC.Fibre.Project24.Roots
#print axioms FC.Fibre.Project24.Roots.Table.split
#print axioms FC.Fibre.Project24.Roots.Table.paired
#print axioms FC.Fibre.Project24.Roots.Table.injective
#print axioms FC.Fibre.Project24.Roots.Table.distinct_marks
