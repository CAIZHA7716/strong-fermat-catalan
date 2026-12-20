import FifthFibres
import FifthRoute

set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace SFC5.Joint
open FC FC.Multiplicity FC.Papers SFC3.Route

def Loc (j : Bool) (x y : ℤ) (p : ℕ) : Prop :=
  ∃ a b d e g s t : ZMod p, IsCoprime s t ∧
    let A := a^2 + 4*b*g + 4*d*e
    let B := 2*a*b + 4*d*g + 2*e^2
    let C := 2*a*d + b^2 + 4*e*g
    let D := 2*a*e + 2*b*d + 2*g^2
    let E := 2*a*g + 2*b*e + d^2
    if j then
      -A+2*D+2*C=s ∧ -B+2*E+2*D=0 ∧ -C+A+2*E=0 ∧ -D+B+A=t ∧
      -E+C+B=0 ∧ -(2*a+3*b+d)+6*(e+g)=1440*x ∧ 2*a+3*b+d+2*(e+g)=288*y
    else
      A=s ∧ B=0 ∧ C=0 ∧ D=t ∧ E=0 ∧ d=40*x ∧ d+5*g=80*y

def special (j : Bool) (x y : ℤ) : Prop :=
  if j then x=0 ∧ y=0 else x=0 ∨ 3*x+4*y=0

def stop (j : Bool) : ℕ := if j then 131 else 173

def Finite : Prop :=
  ∀ (j : Bool) (x y : ℤ), smallBox j x y →
    (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ stop j → Loc j x y p) →
    special j x y

def Both : Prop :=
  ∀ s t b : ℤ, s ≠ 0 → t ≠ 0 → 0 < b → IsCoprime s t → ¬(2:ℤ) ∣ s →
    b^2=s^5+8*t^5 → Directed s t

variable {s t A b z : ℤ} {j : Bool} {v : Coeff}

theorem reduce {x y : ℤ} (hc : IsCoprime s t) (he : equation j v = line s t)
    (hx : nx j v=dx j*x) (hy : ny j v=dy j*y) (p : ℕ) : Loc j x y p := by
  refine ⟨v.a,v.b,v.d,v.e,v.g,s,t,hc.map (Int.castRingHom (ZMod p)),?_⟩
  cases j <;>
    simp only [equation,nx,ny,dx,dy,Coeff.square,Coeff.timesU,line,Coeff.mk.injEq,
      Bool.false_eq_true,ite_true,ite_false] at he hx hy ⊢ <;>
    obtain ⟨hA,hB,hC,hD,hE⟩ := he <;>
    rw [← hA,← hD] <;>
    have hB' := congrArg (fun n : ℤ => (n : ZMod p)) hB <;>
    have hC' := congrArg (fun n : ℤ => (n : ZMod p)) hC <;>
    have hE' := congrArg (fun n : ℤ => (n : ZMod p)) hE <;>
    have hx' := congrArg (fun n : ℤ => (n : ZMod p)) hx <;>
    have hy' := congrArg (fun n : ℤ => (n : ZMod p)) hy <;>
    push_cast at hB' hC' hE' hx' hy' ⊢ <;>
    exact ⟨rfl,hB',hC',rfl,hE',hx',hy'⟩

theorem recover_even (fin : Finite) (hs : s ≠ 0) (ht : t ≠ 0)
    (hc : IsCoprime s t) (ho : ¬(2:ℤ) ∣ s) (h : Directed s t)
    (he : equation j v = line s t) : s=1 ∧ t=1 := by
  obtain ⟨x,y,hx,hy,hb⟩ := joint_box hs ht h ho hc he
  have hh := fin j x y hb (fun p _ _ _ => reduce hc he hx hy p)
  cases j
  · simp only [special,nx,ny,dx,dy,Bool.false_eq_true,ite_false] at hx hy hh
    rcases hh with h|h
    · exact (plain_d ho ht he (by omega)).elim
    · exact (plain_diag ho ht he (by omega)).elim
  · simp only [special,nx,ny,dx,dy,ite_true] at hx hy hh
    exact unit_diag hc he (by omega) (by omega)

theorem even_case (sp : Both) (lift : QuinticLift) (fin : Finite)
    (ha : 0<A) (hb : 0<b) (he : EvenCase A b z) : A=7 ∧ b=3 ∧ z= -2 := by
  obtain ⟨s,t,hs,ht,hc,ho,hb',hz,hA⟩ := he
  obtain ⟨j,v,hv⟩ := lift s t b hs ht hb hc ho hb'
  obtain ⟨rfl,rfl⟩ := recover_even fin hs ht hc ho (sp s t b hs ht hb hc ho hb') hv
  norm_num at hb' hz hA
  exact ⟨by omega,by nlinarith,hz⟩

theorem bruin_of_comparison (h : Spectral 2) (sp : Both)
    (lift : QuinticLift) (fin : Finite) : FC.Papers.Bruin where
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

theorem signed (s : CubicRows) (h1 : Spectral 1) (h2 : Spectral 2)
    (sp : Both) (lift : QuinticLift) (fin : Finite) : SignedRows where
  equalFifth := equal_of_comparison h1
  bruin := bruin_of_comparison h2 sp lift fin
  pss := s.sevenDirect
  bruin8 := s.eightDirect
  reverse8 := s.eightReverse
  bruin9 := s.nineDirect
  brown := s.tenDirect
  dahmen := s.tenReverse
  eleven := s.elevenDirect

theorem strong (s : CubicRows) (ht : Tail) (mixed : Mixed) (noSquare : NoSquare)
    (h1 : Spectral 1) (h2 : Spectral 2) (sp : Both)
    (lift : QuinticLift) (fin : Finite) : FC.Strong :=
  SFC3.Route.strong (signed s h1 h2 sp lift fin) ht mixed noSquare

end SFC5.Joint
#print SFC5.Joint.Finite
#check SFC5.Joint.strong
#print axioms SFC5.Joint.recover_even
#print axioms SFC5.Joint.bruin_of_comparison
#print axioms SFC5.Joint.strong
