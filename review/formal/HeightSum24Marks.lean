import HeightSum24Tail
import HeightInfinity24Flags
import ColumnUse

/-! Mark and chart checks shared by the two Eisenstein covers.
Every embedding sends the given row to the exact complex model. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FC.Fibre.Tail
open Jet

variable {K E : Type} [Field K] [Field E] {ν : Val K} {J : Lift ν E}
    {P : Gain.Profile} {q : ℕ} {z w x : K} {g : ℝ} {menu : Bool → ℝ → Prop}

theorem sample (h : Columns J P q z w x menu g) : Sample ν z w x P q g :=
  ⟨E,_,J,h.zero⟩

theorem charge {r l : Bool} {k : ℤ} (hk : k^2+k+1=if l then 3 else 1) :
    Real.log ‖Infinity24.applied ((Infinity24.alpha r k).1:ℂ)
      ((Infinity24.alpha r k).2:ℂ)‖ = Test.cost (direction l) :=
  Infinity24.alpha_cost r l hk

variable [CharZero K]

def RationalRow (z w x : K) :=
  ∃ m n : ℚ, (m≠0 ∨ n≠0) ∧ (m:K)*(z-w*x)=n*(1-x)

def Irrational (z x : K) := ∀ φ : K →+* ℂ, ¬Mark.RationalPoint (φ z) (φ x)

theorem row_ne (pair : Eisen z w) (x : K) : 1-x≠0 ∨ z-w*x≠0 := by
  by_cases h : 1-x=0
  · right
    have hx : x=1 := (sub_eq_zero.mp h).symm
    rw [hx,mul_one]
    intro he
    have hp := pair.det
    rw [he] at hp
    norm_num at hp
  exact Or.inl h

theorem rational_iff (pair : Eisen z w) (φ : K →+* ℂ) (x : K) :
    RationalRow z w x ↔ Mark.RationalPoint (φ z) (φ x) := by
  obtain ⟨_,hw⟩ := Infinity24.eisen_image pair φ
  constructor
  · rintro ⟨m,n,h,he⟩
    exact ⟨m,n,h,by simpa only [map_mul,map_sub,map_one,map_ratCast,hw] using congrArg φ he⟩
  · rintro ⟨m,n,h,he⟩
    refine ⟨m,n,h,φ.injective ?_⟩
    simpa only [map_mul,map_sub,map_one,map_ratCast,hw] using he

theorem Irrational.row (h : Irrational z x) (pair : Eisen z w) (φ : K →+* ℂ) :
    ¬RationalRow z w x := fun hr => h φ ((rational_iff pair φ x).mp hr)

theorem row_irrat_iff (pair : Eisen z w) (φ : K →+* ℂ) (x : K) :
    ¬RationalRow z w x ↔ Irrational z x :=
  ⟨fun h ψ hp => h ((rational_iff pair ψ x).mpr hp),fun h => h.row pair φ⟩

end FC.Fibre.Tail
#print axioms FC.Fibre.Tail.sample
#print axioms FC.Fibre.Tail.charge
#print axioms FC.Fibre.Tail.row_ne
#print axioms FC.Fibre.Tail.rational_iff
#print axioms FC.Fibre.Tail.row_irrat_iff
