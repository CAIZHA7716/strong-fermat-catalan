import ATGLocalAtlas

/-! A principal square-zero thickening. Its residue field is E, and
the same generator ξ is used for multiplication and for layer one.
The concrete ring will be A[1/q]/(ξ²). -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet
variable {A C E : Type} [CommRing A] [CommRing C] [Field E]
    {q : ℕ} {v : Val E} {p : Period A q v}

structure Thick (p : Period A q v) (C : Type) [CommRing C] where
  ι : A →+* C
  res : C →+* E
  agree : ∀ z, res (ι z)=p.θ z
  surj : Function.Surjective res
  ker : ∀ z, res z=0 ↔ ι p.ξ ∣ z
  ann : ∀ z, ι p.ξ*z=0 ↔ res z=0

namespace Thick
variable (T : Thick p C)

theorem square : RingHom.ker T.res ^ 2=⊥ := by
  rw [sq,eq_bot_iff,Ideal.mul_le]
  intro x hx y hy
  obtain ⟨t,rfl⟩ := (T.ker x).mp hx
  rw [Ideal.mem_bot,mul_assoc,T.ann,map_mul,(show T.res y=0 from hy),mul_zero]

theorem nil : IsNilpotent (RingHom.ker T.res) := ⟨2,T.square⟩

def sectionOf (y : E) := Classical.choose (T.surj y)

theorem eval (y : E) : T.res (T.sectionOf y)=y := Classical.choose_spec (T.surj y)

/-- The evaluation after dividing by ξ is the inverse on the image
of this injection. No ring section of the residue field is chosen. -/
def eps (y : E) := T.ι p.ξ*T.sectionOf y

theorem eps_res (a : C) : T.eps (T.res a)=T.ι p.ξ*a := by
  rw [eps,← sub_eq_zero,← mul_sub,T.ann,map_sub,T.eval,sub_self]

theorem eval_eps (y : E) : T.res (T.eps y)=0 := by
  rw [eps,map_mul,T.agree,p.zero,zero_mul]

theorem inj : Function.Injective T.eps := by
  intro x y h
  rw [eps,eps,← sub_eq_zero,← mul_sub,T.ann,map_sub,T.eval,T.eval] at h
  exact sub_eq_zero.mp h

theorem eps_zero : T.eps 0=0 := by
  rw [eps,T.ann,T.eval]

theorem eps_add (x y : E) : T.eps (x+y)=T.eps x+T.eps y := by
  have h := T.eps_res (T.sectionOf x+T.sectionOf y)
  rw [map_add,T.eval,T.eval,mul_add] at h
  exact h

theorem eps_sub (x y : E) : T.eps (x-y)=T.eps x-T.eps y := by
  have h := T.eps_res (T.sectionOf x-T.sectionOf y)
  rw [map_sub,T.eval,T.eval,mul_sub] at h
  exact h

theorem eps_mul (x : E) (a : C) : T.eps x*a=T.eps (x*T.res a) := by
  rw [eps,mul_assoc,← T.eps_res,map_mul,T.eval]

theorem mul_eps (a : C) (x : E) : a*T.eps x=T.eps (T.res a*x) := by
  rw [mul_comm,T.eps_mul,mul_comm x]

theorem eps_mul_eps (x y : E) : T.eps x*T.eps y=0 := by
  rw [T.eps_mul,T.eval_eps,mul_zero,T.eps_zero]

theorem eps_ξ (a : A) : T.eps (p.θ a)=T.ι (p.ξ*a) := by
  rw [← T.agree,T.eps_res,map_mul]

theorem exact_iff (a : C) : T.res a=0 ↔ ∃ x, T.eps x=a := by
  constructor
  · intro ha
    obtain ⟨b,rfl⟩ := (T.ker a).mp ha
    exact ⟨T.res b,T.eps_res b⟩
  rintro ⟨x,rfl⟩
  exact T.eval_eps x

theorem division (a b : C) (x : E) (h : a=T.eps x) :
    a=T.ι p.ξ*b ↔ T.res b=x := by
  rw [h,← T.eps_res]
  exact T.inj.eq_iff.trans eq_comm

end Thick
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Thick.square
#print axioms FC.Fibre.ATG.Local.Thick.eps_ξ
#print axioms FC.Fibre.ATG.Local.Thick.division
