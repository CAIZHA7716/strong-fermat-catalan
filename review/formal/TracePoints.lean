import TraceLegendre

/-! Direct point counting on the affine model
Y² + (a₁X + a₃)Y = X³ + a₂X² + a₄X + a₆.
The point at infinity cancels in q+1-#E. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Trace

structure Model where
  a₁ : ℤ
  a₂ : ℤ
  a₃ : ℤ
  a₄ : ℤ
  a₆ : ℤ

namespace Model
variable {q : ℕ} [Fact q.Prime]

def lin (E : Model) (x : ZMod q) := E.a₁*x+E.a₃
def rhs (E : Model) (x : ZMod q) := x^3+E.a₂*x^2+E.a₄*x+E.a₆
def disc (E : Model) (x : ZMod q) := (E.lin x)^2+4*E.rhs x
def solutions (E : Model) (x : ZMod q) :=
  {y : ZMod q | y^2+E.lin x*y=E.rhs x}.toFinset
def trace (E : Model) (q : ℕ) [Fact q.Prime] : ℤ :=
  (q:ℤ)-∑ x : ZMod q, ((E.solutions x).card:ℤ)

theorem two_ne (hq : 5≤q) : (2:ZMod q)≠0 := by
  have h₂ : ¬q∣2 := fun h => (show ¬q≤2 by omega) (Nat.le_of_dvd (by decide) h)
  exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 q).mp h₂

theorem counts (E : Model) (hq : 5≤q) (x : ZMod q) :
    ((E.solutions x).card:ℤ)=quadraticChar (ZMod q) (E.disc x)+1 := by
  have ht := two_ne hq
  have hf : (4:ZMod q)≠0 := by rw [show (4:ZMod q)=2*2 by norm_num];exact mul_ne_zero ht ht
  rw [←quadraticChar_card_sqrts (by rw [ZMod.ringChar_zmod_n]; omega : ringChar (ZMod q)≠2)]
  apply congrArg Nat.cast
  apply Finset.card_bij (fun (y : ZMod q) _ => 2*y+E.lin x)
  · intro y hy
    simp only [solutions,Set.mem_toFinset,Set.mem_ofPred_eq] at hy ⊢
    unfold disc
    linear_combination 4*hy
  · intro a _ b _ h
    exact mul_left_cancel₀ ht (add_right_cancel h)
  · intro z hz
    have he : z^2=E.disc x := Set.mem_toFinset.mp hz
    unfold disc at he
    refine ⟨(z-E.lin x)/2,?_,by field_simp;ring⟩
    simp only [solutions,Set.mem_toFinset,Set.mem_ofPred_eq]
    apply mul_left_cancel₀ hf
    field_simp
    linear_combination he

theorem trace_eq (E : Model) (hq : 5≤q) :
    E.trace q = -(∑ x : ZMod q, quadraticChar (ZMod q) (E.disc x)) := by
  rw [trace]
  simp_rw [counts E hq]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  ring

theorem four_square (hq : 5≤q) (r : ZMod q) :
    quadraticChar (ZMod q) (4*r)=quadraticChar (ZMod q) r := by
  have h : quadraticChar (ZMod q) (4:ZMod q)=1 := by
    have h₀ : ((4:ℤ):ZMod q)≠0 := by
      push_cast
      rw [show (4:ZMod q)=2*2 by norm_num]
      exact mul_ne_zero (two_ne hq) (two_ne hq)
    have hs : IsSquare ((4:ℤ):ZMod q) := ⟨2,by norm_num⟩
    simpa only [legendreSym,Int.cast_ofNat] using (legendreSym.eq_one_iff q h₀).mpr hs
  rw [map_mul,h,one_mul]

end Model
end FC.Trace
#print axioms FC.Trace.Model.trace_eq
#print axioms FC.Trace.Model.four_square
