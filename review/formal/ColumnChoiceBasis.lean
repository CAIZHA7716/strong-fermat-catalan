import ColumnChoiceIndex

/-! Certificates for the actual homogeneous row. All bases have
determinant ±1 over the integers. The maximum in the unrestricted
version of the spectral theorem gives exactly the charge in amount. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Jet.Choice
open Fibre Fibre.Infinity24 Real MeasureTheory

def massB (P : Gain.Profile) :=
  ∫ z in Set.Ioi (0:ℝ), (Zero.orderAt P z:ℝ)/z

theorem massB_nonneg (P : Gain.Profile) : 0≤massB P := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro z hz
  exact div_nonneg (by positivity) (le_of_lt hz)

def lineHeight (α : ℤ × ℤ) := log ‖applied (α.1:ℂ) (α.2:ℂ)‖

def Coordinates {K : Type} [Field K] (A B y : K) (u S : ℝ) :=
  ∃ α β : ℤ × ℤ,
    (α.1*β.2-α.2*β.1=1 ∨ α.1*β.2-α.2*β.1= -1) ∧
    (∃ t : K, t≠0 ∧ A=t*(α.1+y*β.1) ∧ B=t*(α.2+y*β.2)) ∧
    (∀ (v : Val K) (q : ℕ), Normal v q → min (v (α.1:K)) (v (α.2:K))=0) ∧
    (∀ P, max (lineHeight α) (-massB P/2)*u = S*u)

variable {K : Type} [Field K] {A B z w x y : K} {l : Bool}
    {ν : Val K} {M : Menu} {extra : Prop} {a : Index K}

theorem plain_basis (hn : A≠0 ∨ B≠0) (h : y*A=B ∨ y*B=A) :
    Coordinates A B y 0 0 := by
  rcases h with h|h
  · have hA : A≠0 := by
      intro e
      rw [e,mul_zero] at h
      exact (hn.resolve_left (not_not.mpr e)) h.symm
    refine ⟨(1,0),(0,1),Or.inl (by norm_num),⟨A,hA,by simp,?_⟩,
      fun _ _ hv => alpha_min hv false 0,fun _ => by simp⟩
    simpa only [Int.cast_zero,Int.cast_one,zero_add,mul_one] using h.symm.trans (mul_comm y A)
  · have hB : B≠0 := by
      intro e
      rw [e,mul_zero] at h
      exact (hn.resolve_right (not_not.mpr e)) h.symm
    refine ⟨(0,1),(1,0),Or.inr (by norm_num),⟨B,hB,?_,by simp⟩,
      fun _ _ hv => alpha_min hv true 0,fun _ => by simp⟩
    simpa only [Int.cast_zero,Int.cast_one,zero_add,mul_one] using h.symm.trans (mul_comm y B)

theorem flag_basis (h : Flag z x l y) (u S : ℝ) (hc : Test.cost (direction l)*u=S*u) :
    Coordinates (1-x) (z-z^2*x) y u S := by
  obtain ⟨r,k,hk,he⟩ := flag_integral h
  refine ⟨alpha r k,beta r,?_,he,fun _ _ hv => alpha_min hv r k,?_⟩
  · rw [basis_det]
    cases r <;> simp
  · intro P
    have hp : -massB P/2 ≤ Test.cost (direction l) := by
      have h₀ : 0<Test.cost (direction l) := flag_pos l
      linarith only [h₀,massB_nonneg P]
    rw [lineHeight,Tail.charge hk,max_eq_left hp,hc]

theorem basis [CharZero K] (pair : Eisen z w) (ha : Legal ν z w x M extra a) :
    Coordinates (1-x) (z-w*x) (chart a) (weight a) (fee a) := by
  rcases a with y|⟨l,y⟩|⟨l,y,r⟩
  · exact plain_basis (Tail.row_ne pair x) ha.1
  · rw [pair.canonical.2]
    exact flag_basis ha.2.1 0 0 (by simp)
  · rw [pair.canonical.2]
    exact flag_basis ha.1 r (Test.cost (direction l)) rfl

end FC.Jet.Choice
#print axioms FC.Jet.Choice.massB_nonneg
#print axioms FC.Jet.Choice.basis
