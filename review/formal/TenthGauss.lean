import TenthSplit
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! Factor a primitive square plus a square which is a cube. Only the
valuation of the coefficient 3 survives in the product for the first leg.
The exponent on this leg is arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace FC.Tenth
open Zsqrtd
variable {a b c t : ℕ}

theorem gaussian_fourth (z : GaussianInt) (hz : IsUnit z) : z^4=1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) z).mpr hz
  rw [norm_def] at h
  have hx : -1≤z.re ∧ z.re≤1 := by constructor <;> nlinarith [sq_nonneg z.im]
  have hy : -1≤z.im ∧ z.im≤1 := by constructor <;> nlinarith [sq_nonneg z.re]
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  apply Zsqrtd.ext <;>
    simp only [show (4:ℕ)=2+2 by decide,pow_add,pow_two,re_mul,im_mul,re_one,im_one] <;>
    generalize he : z.re = x at * <;> generalize hf : z.im = y at * <;>
    interval_cases x <;> interval_cases y <;> norm_num at h <;> norm_num

theorem odd_cube (hg : a.Coprime t) (he : a^2+t^2=b^3) : Odd (b^3) := by
  by_contra hn
  have h2 : 2∣b := Nat.prime_two.dvd_of_dvd_pow (show 2∣b^3 by
    by_contra h;exact hn ⟨b^3/2,by omega⟩)
  have h4 : 4∣b^3 := (show 4∣b^2 by exact pow_dvd_pow_of_dvd h2 2).trans
    (pow_dvd_pow b (by decide))
  have sq4 (x : ℕ) : x^2%4=0 ∧ 2∣x ∨ x^2%4=1 := by
    rw [Nat.pow_mod]
    have ht := Nat.mod_lt x (by decide : 0<4)
    generalize hm : x%4=m at ht ⊢
    interval_cases m <;> norm_num <;> omega
  have hh := sq4 a
  have ht := sq4 t
  have hm : 2 ∣ a.gcd t := Nat.dvd_gcd (by omega) (by omega)
  rw [hg.gcd_eq_one] at hm
  omega

theorem cube_factor (hg : a.Coprime t) (he : a^2+t^2=b^3) :
    ∃ v w : ℤ, (t:ℤ)=v*(v^2-3*w^2) ∧ (a:ℤ)=w*(3*v^2-w^2) := by
  let z : GaussianInt := ⟨t,a⟩
  have hz : z*star z=(b:GaussianInt)^3 := by
    rw [←Zsqrtd.norm_eq_mul_conj]
    have hn : z.norm=(b:ℤ)^3 := by
      have hx : (a:ℤ)^2+(t:ℤ)^2=(b:ℤ)^3 := by exact_mod_cast he
      rw [norm_def]
      change (t:ℤ)*t-(-1:ℤ)*a*a=_
      linarith
    rw [hn]
    push_cast
    rfl
  have hs : z+star z=((2*t:ℕ):GaussianInt) := by
    apply Zsqrtd.ext <;> simp [z]; ring
  have hc : (b^3).Coprime (2*t) :=
    (Nat.coprime_two_left.mpr (odd_cube hg he)).symm.mul_right (by
      rw [←he, pow_two t, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]
      exact (hg.pow_left 2).gcd_eq_one)
  have hi : IsCoprime (z*star z) (z+star z) := by
    rw [hz,hs]
    simpa using hc.isCoprime.map (Int.castRingHom GaussianInt)
  have hzp : IsCoprime z (star z) := by
    obtain ⟨s,r,hr⟩ := hi
    exact ⟨s*star z+r,r,by linear_combination hr⟩
  obtain ⟨u,ε,hu⟩ := exists_associated_pow_of_mul_eq_pow' hzp hz
  have hv := gaussian_fourth (ε:GaussianInt) ε.isUnit
  have he9 : (ε:GaussianInt)^9=(ε:GaussianInt) := by
    rw [show 9=4*2+1 by decide,pow_succ,pow_mul,hv,one_pow,one_mul]
  let d := u*(ε:GaussianInt)^3
  have hp : d^3=z := by
    unfold d
    rw [mul_pow,←pow_mul,show 3*3=9 by decide,he9,hu]
  refine ⟨d.re,d.im,?_,?_⟩
  · have h := congrArg Zsqrtd.re hp.symm
    simp only [show (3:ℕ)=2+1 by decide,pow_succ,pow_zero,re_one,im_one,re_mul,im_mul] at h
    change z.re=_
    linear_combination h
  · have h := congrArg Zsqrtd.im hp.symm
    simp only [show (3:ℕ)=2+1 by decide,pow_succ,pow_zero,re_one,im_one,re_mul,im_mul] at h
    change z.im=_
    linear_combination h

theorem gaussian (hp : Primitive (a^2) (b^3) (c^10)) (hs : a^2+c^10=b^3) :
    ∃ t u q, Split t u q c ∧ b=t^2+u^2 := by
  have hc : a.Coprime (c^5) := by
    have h : (a^2).Coprime (c^10) := hp.2.2.2.2.1
    rw [Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at h
    exact h.pow_right 5
  have hh : a^2+(c^5)^2=b^3 := by rw [←pow_mul];exact hs
  obtain ⟨v,w,hv,hw⟩ := cube_factor hc hh
  have h1 := congrArg Int.natAbs hv
  have h2 := congrArg Int.natAbs hw
  rw [Int.natAbs_natCast,Int.natAbs_mul] at h1 h2
  let t := v.natAbs
  let u := w.natAbs
  let q := (v^2-3*w^2).natAbs
  have ht : t≠0 := by
    intro hz
    have eq : c^5=0 := by rw [h1,show v.natAbs=0 from hz,zero_mul]
    have := hp.2.2.1;rw [show c^10=(c^5)^2 by ring,eq] at this;norm_num at this
  have hu : u≠0 := by
    intro hz
    have eq : a=0 := by rw [h2,show w.natAbs=0 from hz,zero_mul]
    have := hp.1;rw [eq] at this;norm_num at this
  have hq : q≠0 := by
    intro hz
    have eq : c^5=0 := by change c^5=t*q at h1;rw [h1,hz,mul_zero]
    have := hp.2.2.1;rw [show c^10=(c^5)^2 by ring,eq] at this;norm_num at this
  have ht2 : ((t^2:ℕ):ℤ)=v^2 := by simp [t,sq_abs]
  have hu2 : ((u^2:ℕ):ℤ)=w^2 := by simp [u,sq_abs]
  refine ⟨t,u,q,⟨by omega,by omega,by omega,?_,h1.symm,?_⟩,?_⟩
  · exact (hc.symm.coprime_dvd_left (show t∣c^5 from ⟨_,h1⟩)).coprime_dvd_right
      (show u∣a from ⟨_,h2⟩)
  · have hn : (q:ℤ)=|v^2-3*w^2| := Int.natCast_natAbs _
    rw [←ht2,←hu2] at hn
    rcases le_total ((t^2:ℕ):ℤ) (3*((u^2:ℕ):ℤ)) with le|le
    · rw [abs_of_nonpos (sub_nonpos.mpr le)] at hn;omega
    rw [abs_of_nonneg (sub_nonneg.mpr le)] at hn;omega
  · apply Nat.pow_left_injective (by decide : (3:ℕ)≠0)
    change b^3=(t^2+u^2)^3
    rw [←hh]
    apply Int.ofNat_inj.mp
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_add,ht2,hu2,Nat.cast_pow,Nat.cast_pow,hw,hv]
    ring

end FC.Tenth
#print axioms FC.Tenth.gaussian
