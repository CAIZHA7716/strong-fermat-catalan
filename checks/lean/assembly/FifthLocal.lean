import FifthBox
import FifthGauss
import FifthSplit
import Mathlib.Data.ZMod.Basic

/- The remaining finite assertion refers only to two integer rectangles
   and congruences in ZMod p. A pair (0,0) mod p is allowed even if the
   lift is nonzero. The integral argument needs no primitivity of (x,y). -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SFC5

def Loc (j : Bool) (x y : ℤ) (p : ℕ) : Prop :=
  ∃ a b d e g s t : ZMod p, IsCoprime s t ∧
    let A := a^2 + 4*b*g + 4*d*e
    let B := 2*a*b + 4*d*g + 2*e^2
    let C := 2*a*d + b^2 + 4*e*g
    let D := 2*a*e + 2*b*d + 2*g^2
    let E := 2*a*g + 2*b*e + d^2
    if j then
      -A+2*D+2*C=s ∧ -B+2*E+2*D=0 ∧ -C+A+2*E=0 ∧ -D+B+A=t ∧
      -E+C+B=0 ∧ e=x ∧ g=y
    else
      A=s ∧ B=0 ∧ C=0 ∧ D=t ∧ E=0 ∧ b=x ∧ d-e=y

def FiniteProjection : Prop :=
  ∀ (j : Bool) (x y : ℤ), box j x y →
    (∀ p : ℕ, p.Prime → 3 ≤ p → p ≠ 5 → p ≤ 239 → Loc j x y p) →
    x=0 ∧ y=0

def QuinticLift : Prop :=
  ∀ s t b : ℤ, s ≠ 0 → t ≠ 0 → 0 < b → IsCoprime s t → ¬(2:ℤ) ∣ s →
    b^2=s^5+8*t^5 → ∃ j v, equation j v = line s t

def EvenSpectral : Prop :=
  ∀ s t b : ℤ, s ≠ 0 → t ≠ 0 → 0 < b → IsCoprime s t → ¬(2:ℤ) ∣ s →
    b^2=s^5+8*t^5 → Compare (s^5) (8*t^5)

variable {s t A b z : ℤ} {j : Bool} {v : Coeff}

theorem local_of_eq (hc : IsCoprime s t) (he : equation j v = line s t) (p : ℕ) :
    Loc j (proj j v).1 (proj j v).2 p := by
  refine ⟨v.a,v.b,v.d,v.e,v.g,s,t,hc.map (Int.castRingHom (ZMod p)),?_⟩
  cases j <;>
    simp only [equation,proj,Coeff.square,Coeff.timesU,line,Coeff.mk.injEq,
      Bool.false_eq_true,ite_true,ite_false] at he ⊢ <;>
    obtain ⟨hA,hB,hC,hD,hE⟩ := he <;>
    rw [← hA,← hD] <;>
    have hB' := congrArg (fun n : ℤ => (n : ZMod p)) hB <;>
    have hC' := congrArg (fun n : ℤ => (n : ZMod p)) hC <;>
    have hE' := congrArg (fun n : ℤ => (n : ZMod p)) hE <;>
    push_cast at hB' hC' hE' ⊢ <;>
    simp only [hB',hC',hE',and_self]

theorem recover_even (fin : FiniteProjection) (hs : s ≠ 0) (ht : t ≠ 0)
    (hc : IsCoprime s t) (ho : ¬(2:ℤ) ∣ s) (h : Compare (s^5) (8*t^5))
    (he : equation j v = line s t) : s=1 ∧ t=1 := by
  obtain ⟨h1,h2⟩ := fin j _ _ (projection_bound hs h he)
    (fun p _ _ _ _ => local_of_eq hc he p)
  cases j
  · exact (even_zero ht ho v he h1 (sub_eq_zero.mp h2)).elim
  · exact odd_zero hc v he h1 h2

theorem even_case (sp : EvenSpectral) (lift : QuinticLift) (fin : FiniteProjection)
    (ha : 0<A) (hb : 0<b) (he : EvenCase A b z) : A=7 ∧ b=3 ∧ z= -2 := by
  obtain ⟨s,t,hs,ht,hc,ho,hb',hz,hA⟩ := he
  obtain ⟨j,v,hv⟩ := lift s t b hs ht hb hc ho hb'
  obtain ⟨rfl,rfl⟩ := recover_even fin hs ht hc ho (sp s t b hs ht hb hc ho hb') hv
  norm_num at hb' hz hA
  exact ⟨by omega,by nlinarith,hz⟩

theorem bruin_of_comparison (h : Spectral 2) (sp : EvenSpectral)
    (lift : QuinticLift) (fin : FiniteProjection) : FC.Papers.Bruin where
  sum := fun _ _ _ ha hb _ hc he => Gauss.plus ha hb hc he
  diff := by
    intro a b z ha hb hz hg he
    have hc : IsCoprime (b:ℤ) z := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using hg
    have ha' : (0:ℤ)<a := by omega
    have hb' : (0:ℤ)<b := by omega
    rcases split_diff h.limit.bound ha' hb' hz hc he with hn|hn
    · left;omega
    · have hh := even_case sp lift fin ha' hb' hn
      right;omega

end SFC5
#print axioms SFC5.local_of_eq
#print axioms SFC5.recover_even
#print axioms SFC5.bruin_of_comparison
