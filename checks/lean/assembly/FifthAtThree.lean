import FifthBox
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
namespace SFC5.AtThree

theorem plain3 : ∀ a b d e g : ZMod 3,
    2*a*b + 4*d*g + 2*e^2 = 0 →
    2*a*d + b^2 + 4*e*g = 0 →
    2*a*g + 2*b*e + d^2 = 0 → b-(d-e)=0 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
theorem unit3 : (∀ a b d e g : ZMod 3,
    let A := a^2 + 4*b*g + 4*d*e;
    let B := 2*a*b + 4*d*g + 2*e^2;
    let C := 2*a*d + b^2 + 4*e*g;
    let D := 2*a*e + 2*b*d + 2*g^2;
    let E := 2*a*g + 2*b*e + d^2;
    -B+2*E+2*D=0 → -C+A+2*E=0 → -E+C+B=0 →
    (-A+2*D+2*C≠0 ∨ -D+B+A≠0) →
    -A+2*D+2*C≠0 ∧ -D+B+A≠0 ∧
     ((a≠0 ∧ b+a=0 ∧ d-a=0 ∧ e=0 ∧ g=0) ∨
      (b≠0 ∧ a=0 ∧ d=0 ∧ e-b=0 ∧ g+b=0))) := by
  dsimp only
  decide +kernel

theorem cast (z : ℤ) : (z : ZMod 3)=0 ↔ (3:ℤ) ∣ z :=
  ZMod.intCast_zmod_eq_zero_iff_dvd z 3

variable {s t : ℤ}
theorem plain (v : Coeff) (he : v.square = line s t) : (3:ℤ) ∣ v.b-(v.d-v.e) := by
  obtain ⟨a,b,d,e,g⟩ := v
  simp only [Coeff.square,line,Coeff.mk.injEq] at he ⊢
  obtain ⟨_,hB,hC,_,hE⟩ := he
  have x := congrArg (fun n : ℤ => (n:ZMod 3)) hB
  have y := congrArg (fun n : ℤ => (n:ZMod 3)) hC
  have z := congrArg (fun n : ℤ => (n:ZMod 3)) hE
  rw [← cast]
  push_cast at x y z ⊢
  exact plain3 _ _ _ _ _ x y z

theorem cop9 {x : ℤ} (hx : ¬(3:ℤ) ∣ x) : IsCoprime (9:ℤ) x := by
  have hc : IsCoprime (3:ℤ) x := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
      (by rw [←Int.natCast_dvd]; exact hx)
  exact hc.pow_left (m:=2)

theorem unit (v : Coeff) (hc : IsCoprime s t) (he : v.square.timesU = line s t) :
    ¬(3:ℤ) ∣ s ∧ ¬(3:ℤ) ∣ t ∧ (9:ℤ) ∣ v.e+v.g ∧ (9:ℤ) ∣ 2*v.a+3*v.b+v.d := by
  obtain ⟨a,b,d,e,g⟩ := v
  simp only [Coeff.square,Coeff.timesU,line,Coeff.mk.injEq] at he ⊢
  obtain ⟨hA,hB,hC,hD,hE⟩ := he
  have x := congrArg (fun n : ℤ => (n:ZMod 3)) hB
  have y := congrArg (fun n : ℤ => (n:ZMod 3)) hC
  have z := congrArg (fun n : ℤ => (n:ZMod 3)) hE
  have hs := congrArg (fun n : ℤ => (n:ZMod 3)) hA
  have ht := congrArg (fun n : ℤ => (n:ZMod 3)) hD
  push_cast at x y z hs ht
  have nz : (s:ZMod 3)≠0 ∨ (t:ZMod 3)≠0 := by
    obtain ⟨u,v,h⟩ := hc.map (Int.castRingHom (ZMod 3))
    change u*(s:ZMod 3)+v*(t:ZMod 3)=1 at h
    by_contra! hn
    rw [hn.1,hn.2] at h
    norm_num at h
  have h := unit3 a b d e g x y z
  rw [hs,ht] at h
  specialize h nz
  rw [←Int.cast_add,←Int.cast_sub,←Int.cast_sub,←Int.cast_add] at h
  simp only [ne_eq, cast] at h
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with ⟨hu,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩⟩|⟨hu,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩⟩
  · have hb : b= -a+3*i := by omega
    have hd : d= a+3*j := by omega
    subst b d e g
    constructor
    · apply ((cop9 (x:=2) (by decide)).mul_right (cop9 hu)).dvd_of_dvd_mul_left
      refine ⟨2*i*k+j^2-i^2-4*k*l-4*j*l-2*k^2,?_⟩
      linear_combination hE
    · apply (cop9 hu).dvd_of_dvd_mul_left
      let w := (Coeff.mk 0 i j k l).square.timesU
      refine ⟨-(a*i+a*j+w.b+2*w.d),?_⟩
      simp only [w,Coeff.square,Coeff.timesU]
      linear_combination hB+2*hC
  · have he : e=b+3*k := by omega
    have hg : g= -b+3*l := by omega
    subst a d e g
    constructor
    · apply ((cop9 (x:=4) (by decide)).mul_right (cop9 hu)).dvd_of_dvd_mul_left
      refine ⟨-(b^2+4*b*j-4*b*l+i^2+4*j*k+2*i*j+4*k*l+
        8*i*l+4*j^2+8*i*k+8*l^2),?_⟩
      linear_combination 2*hB+hC+2*hE
    · apply (cop9 hu).dvd_of_dvd_mul_left
      let w := (Coeff.mk i 0 j k l).square.timesU
      refine ⟨-(b^2-2*b*i+5*b*j+2*b*k-4*b*l+2*w.b+w.d+w.g),?_⟩
      simp only [w,Coeff.square,Coeff.timesU]
      linear_combination 2*hB+hC+hE

end SFC5.AtThree
#print axioms SFC5.AtThree.plain3
#print axioms SFC5.AtThree.unit3
#print axioms SFC5.AtThree.unit
