import FifthDescent
import FifthSplit
import TenthGauss

/- Positive sign of (2,4,5), with no height input. The Gaussian
   fourth-unit theorem is reused from the general tenth-power code. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace SFC5.Gauss
open Zsqrtd
variable {a t c b : ℕ} {S D : ℤ}

theorem odd_fifth (hc : t.Coprime c) (he : a^2+t^2=c^5) : Odd (c^5) := by
  have hn : ¬2 ∣ c := by
    intro h
    have hd : 4 ∣ c^5 := (show 4 ∣ c^2 from pow_dvd_pow_of_dvd h 2).trans
      (pow_dvd_pow c (by decide))
    have ho : ¬2 ∣ t := by
      intro h'
      have hh := Nat.dvd_gcd h' h
      rw [hc.gcd_eq_one] at hh;omega
    have sq4 (n : ℕ) : (n^2%4=0 ∧ 2 ∣ n) ∨ n^2%4=1 := by
      rw [Nat.pow_mod]
      have ht := Nat.mod_lt n (by decide : 0<4)
      generalize hn : n%4=m at ht ⊢
      interval_cases m <;> norm_num <;> omega
    have := sq4 a
    have := sq4 t
    omega
  have hh : ¬2 ∣ c^5 := fun h => hn (Nat.prime_two.dvd_of_dvd_pow h)
  exact ⟨c^5/2,by omega⟩

def F (S D : ℤ) : ℤ := S^4-10*S^2*D^2+5*D^4

theorem factor (hc : t.Coprime c) (he : a^2+t^2=c^5) :
    ∃ S D : ℤ, (t:ℤ)=S*F S D ∧ (a:ℤ)=D*F D S := by
  let z : GaussianInt := ⟨t,a⟩
  have hz : z*star z=(c:GaussianInt)^5 := by
    rw [←Zsqrtd.norm_eq_mul_conj]
    have hn : z.norm=(c:ℤ)^5 := by
      have hx : (a:ℤ)^2+(t:ℤ)^2=(c:ℤ)^5 := by exact_mod_cast he
      rw [norm_def]
      change (t:ℤ)*t-(-1:ℤ)*a*a=_
      linarith
    rw [hn];push_cast;rfl
  have hs : z+star z=((2*t:ℕ):GaussianInt) := by
    apply Zsqrtd.ext <;> simp [z]; ring
  have hh : (c^5).Coprime (2*t) :=
    (Nat.coprime_two_left.mpr (odd_fifth hc he)).symm.mul_right (hc.symm.pow_left 5)
  have hi : IsCoprime (z*star z) (z+star z) := by
    rw [hz,hs]
    simpa using hh.isCoprime.map (Int.castRingHom GaussianInt)
  have hg : IsCoprime z (star z) := by
    obtain ⟨s,r,hr⟩ := hi
    exact ⟨s*star z+r,r,by linear_combination hr⟩
  obtain ⟨u,ε,hu⟩ := exists_associated_pow_of_mul_eq_pow' hg hz
  have hu5 : (ε:GaussianInt)^5=ε := by
    rw [show 5=4+1 by decide,pow_succ,FC.Tenth.gaussian_fourth (ε:GaussianInt) ε.isUnit,one_mul]
  let d := u*(ε:GaussianInt)
  have hp : d^5=z := by unfold d;rw [mul_pow,hu5,hu]
  refine ⟨d.re,d.im,?_,?_⟩
  · have h := congrArg Zsqrtd.re hp.symm
    simp only [show (5:ℕ)=4+1 by decide,pow_succ,pow_zero,re_one,im_one,re_mul,im_mul] at h
    change z.re=_
    unfold F
    linear_combination h
  · have h := congrArg Zsqrtd.im hp.symm
    simp only [show (5:ℕ)=4+1 by decide,pow_succ,pow_zero,re_one,im_one,re_mul,im_mul] at h
    change z.im=_
    unfold F
    linear_combination h

theorem extract {w : ℤ} (hc : IsCoprime S D) (he : S*F S D=w^2) :
    ∃ d v : ℤ, Twist.Kind d ∧ (F S D=d*v^2 ∨ F S D= -(d*v^2)) := by
  by_cases h : (5:ℤ) ∣ S
  · obtain ⟨m,hm⟩ := h
    let Q := D^4+S*(25*m^3-10*m*D^2)
    have hQ : F S D=5*Q := by unfold Q F;rw [hm];ring
    have hp : IsCoprime S Q := hc.pow_right.add_mul_left_right _
    have h5 : IsCoprime 5 Q := hp.of_isCoprime_of_dvd_left ⟨m,hm⟩
    have hh : Q*(S*5)=w^2 := by rw [hQ] at he;linarith only [he]
    obtain ⟨v,hv|hv⟩ := Int.sq_of_isCoprime (hp.mul_left h5).symm hh
    · exact ⟨5,v,Or.inr rfl,Or.inl (by rw [hQ,hv])⟩
    · exact ⟨5,v,Or.inr rfl,Or.inr (by rw [hQ,hv];ring)⟩
  · have h5 : IsCoprime S 5 := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
        (by rw [←Int.natCast_dvd];exact h)).symm
    have hg : IsCoprime S (F S D) := by
      rw [show F S D=5*D^4+S*(S^3-10*S*D^2) by unfold F;ring]
      exact (h5.mul_right hc.pow_right).add_mul_left_right _
    obtain ⟨v,hv⟩ := Int.sq_of_isCoprime hg.symm ((mul_comm _ _).trans he)
    exact ⟨1,v,Or.inl rfl,by simpa using hv⟩

theorem obstruction {w : ℤ} (hc : IsCoprime S D) (hs : S ≠ 0) (hd : D ≠ 0)
    (ho : ¬(2:ℤ) ∣ S^2+D^2) (he : S*F S D=w^2) : False := by
  obtain ⟨d,v,hh,hv|hv⟩ := extract hc he
  · exact Twist.no_quartic hh hs hd hv
  obtain ⟨u,hu⟩ : (2:ℤ) ∣ S^2+D^2-1 := by omega
  have h4 : (4:ℤ) ∣ F S D - 1 := by
    refine ⟨D^2*(D^2-3*S^2)+u*(u+1),?_⟩
    unfold F
    linear_combination (S^2+D^2+1+2*u)*hu
  rw [hv] at h4
  have ht := Twist.sq4 v
  unfold Twist.square4 at ht
  rcases hh with rfl|rfl <;> omega

theorem plus (ha : 0<a) (hb : 0<b) (hc : b.Coprime c)
    (he : a^2+b^4=c^5) : False := by
  have hc' := hc.pow_left 2
  have ht : a^2+(b^2)^2=c^5 := by rw [←pow_mul];exact he
  obtain ⟨S,D,hS,hD⟩ := factor hc' ht
  push_cast at hS
  have hn : (a:ℤ)^2+((b:ℤ)^2)^2=(c:ℤ)^5 := by exact_mod_cast ht
  have hg : IsCoprime ((b:ℤ)^2) ((c:ℤ)^5) := by
    exact_mod_cast (hc'.pow_right 5).isCoprime
  have hi : IsCoprime ((b:ℤ)^2) (a:ℤ) := by
    have hh := hg.add_mul_left_right (-(b:ℤ)^2)
    rw [show (c:ℤ)^5+(b:ℤ)^2*(-(b:ℤ)^2)=(a:ℤ)^2 by linarith only [hn]] at hh
    exact hh.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide))
  have hsd := (hi.of_isCoprime_of_dvd_left (show S ∣ (b:ℤ)^2 from ⟨_,hS⟩)).of_isCoprime_of_dvd_right
    (show D ∣ (a:ℤ) from ⟨_,hD⟩)
  have hs : S ≠ 0 := by
    intro e;rw [e,zero_mul] at hS
    exact (sq_pos_of_pos (show (0:ℤ)<b by omega)).ne' hS
  have hd : D ≠ 0 := by intro e;rw [e,zero_mul] at hD;omega
  have ho : ¬(2:ℤ) ∣ S^2+D^2 := by
    intro h
    have hh : (S^2+D^2)^5=(c:ℤ)^5 := by
      rw [←hn,hS,hD];unfold F;ring
    have he' : (2:ℤ) ∣ (c:ℤ)^5 := hh ▸ h.trans (dvd_pow_self _ (by decide))
    obtain ⟨n,hn'⟩ := odd_fifth hc' ht
    have hn'' : (c:ℤ)^5=2*(n:ℤ)+1 := by exact_mod_cast hn'
    omega
  exact obstruction hsd hs hd ho hS.symm

end SFC5.Gauss
#print axioms SFC5.Gauss.plus
