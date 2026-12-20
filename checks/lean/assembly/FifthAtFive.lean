import FifthBox
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
namespace SFC5.AtFive

set_option synthInstance.maxSize 4096 in
theorem rule : (∀ a b d e g : ZMod 5,
    let A := a^2 + 4*b*g + 4*d*e;
    let B := 2*a*b + 4*d*g + 2*e^2;
    let C := 2*a*d + b^2 + 4*e*g;
    let D := 2*a*e + 2*b*d + 2*g^2;
    let E := 2*a*g + 2*b*e + d^2;
    (B=0 → C=0 → E=0 → (A≠0 ∨ D≠0) → d=0) ∧
    (-B+2*E+2*D=0 → -C+A+2*E=0 → -E+C+B=0 →
      (-A+2*D+2*C≠0 ∨ -D+B+A≠0) → -(2*a+3*b+d)+6*(e+g)=0)) := by
  dsimp only
  decide +kernel

variable {s t : ℤ}

theorem five (v : Coeff) {j : Bool} (hc : IsCoprime s t) (he : equation j v = line s t) :
    (5:ℤ) ∣ if j then -(2*v.a+3*v.b+v.d)+6*(v.e+v.g) else v.d := by
  obtain ⟨a,b,d,e,g⟩ := v
  have nz : (s:ZMod 5)≠0 ∨ (t:ZMod 5)≠0 := by
    obtain ⟨u,v,h⟩ := hc.map (Int.castRingHom (ZMod 5))
    change u*(s:ZMod 5)+v*(t:ZMod 5)=1 at h
    by_contra! hn
    rw [hn.1,hn.2] at h
    simp only [mul_zero,add_zero] at h
    exact (by decide : (0:ZMod 5)≠1) h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  cases j <;>
    simp only [equation,Coeff.square,Coeff.timesU,line,Coeff.mk.injEq,
      Bool.false_eq_true,ite_true,ite_false] at he ⊢ <;>
    obtain ⟨hA,hB,hC,hD,hE⟩ := he <;>
    rw [←hA,←hD] at nz <;>
    have x := congrArg (fun n : ℤ => (n:ZMod 5)) hB <;>
    have y := congrArg (fun n : ℤ => (n:ZMod 5)) hC <;>
    have z := congrArg (fun n : ℤ => (n:ZMod 5)) hE <;>
    push_cast at x y z nz ⊢
  · exact (rule a b d e g).1 x y z nz
  · exact (rule a b d e g).2 x y z nz

end SFC5.AtFive
#print axioms SFC5.AtFive.five
