import MordellLifts
import LiteratureLow

/- A nonzero reduced point on E can be normalized at 3. Lifting twice
   either recognizes the unit point or decreases its denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace FC.Mordell

variable {s : ℤ} {x u v : ℚ}

theorem descent (hs : s=1 ∨ s= -1) (hx : clean x) (h : E s x) :
    s= -1 ∧ x=1 := by
  generalize hd : x.den=n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    obtain ⟨y,hy,hf,he⟩ := liftE hs hx h
    have h1 := (decrease hy (Or.inr rfl) he).1
    rcases h1.eq_or_lt with hd'|hl
    · exact terminal hs hx h hy hf he hd'.symm
    obtain ⟨z,hz,hg,hr⟩ := liftF hs hy hf
    have h2 := (decrease hz (Or.inl rfl) hr).1
    obtain ⟨rfl,rfl⟩ := ih z.den (by omega) hz hg rfl
    norm_num at hr
    have hh : y=1 := by linarith
    rw [hh] at he
    norm_num at he
    exact ⟨rfl,by linarith⟩

theorem rational (hs : s=1 ∨ s= -1) (hu : u≠0) (hv : v≠0)
    (he : v^2=u^3-s) : s= -1 ∧ u=2 := by
  have hx : u-s≠0 := by
    intro h
    have ht := sub_eq_zero.mp h
    rw [ht] at he
    apply hv
    rcases hs with rfl|rfl <;> norm_num at he <;> exact he
  have h : E s (u-s) := by
    refine ⟨v,?_⟩
    rw [he]
    rcases hs with rfl|rfl <;> push_cast <;> ring
  obtain ⟨z,hz,hc,hor⟩ := normalize h hx (Or.inl rfl)
  obtain ⟨rfl,rfl⟩ := descent hs hz hc
  refine ⟨rfl,?_⟩
  rcases hor with h0|h0 <;> norm_num at h0 <;> grind

open Papers

theorem plus : Direct 6 basic := by
  rintro a y z ⟨ha,hy,hz,hg,he⟩
  have hq : (z:ℚ)≠0 := by exact_mod_cast hz
  have hy' : (y:ℚ)≠0 := by exact_mod_cast hy
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have he' : (a:ℚ)^2+(y:ℚ)^3=(z:ℚ)^6 := by exact_mod_cast he
  have hu : -(y:ℚ)/z^2=2 := by
    refine (rational (s:= -1) (v:=(a:ℚ)/z^3) (Or.inr rfl)
      (div_ne_zero (neg_ne_zero.mpr hy') (pow_ne_zero _ hq))
      (div_ne_zero ha'.ne' (pow_ne_zero _ hq)) ?_).2
    push_cast
    field_simp
    linarith
  have yy : y= -2*z^2 := by
    have hyq : (y:ℚ)= -2*(z:ℚ)^2 := by field_simp at hu;linarith
    exact_mod_cast hyq
  have hdiv : z∣y := ⟨-2*z,by rw [yy];ring⟩
  have hdz : z.natAbs ∣ y.natAbs := Int.natAbs_dvd_natAbs.mpr hdiv
  have hone : z.natAbs=1 := Nat.eq_one_of_dvd_one
    (hg.gcd_eq_one ▸ Nat.dvd_gcd hdz (dvd_refl z.natAbs))
  have hz' : z=1 ∨ z= -1 := by omega
  have yy' : y= -2 := by rcases hz' with rfl|rfl <;> norm_num at yy <;> exact yy
  have hae : (a:ℤ)^2=9 := by
    rcases hz' with rfl|rfl <;> rw [yy'] at he <;> norm_num at he <;> linarith
  have ha3 : a=3 := by
    have : (a:ℤ)=3 := by nlinarith [show (0:ℤ)<a by omega]
    omega
  rw [ha3,yy',hone]
  decide

theorem minus : Reverse 6 [] := by
  intro a b c ha hb hc _ he
  have hb' : (0:ℚ)<b := by exact_mod_cast hb
  have hc' : (0:ℚ)<c := by exact_mod_cast hc
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have he' : (a:ℚ)^2+(c:ℚ)^6=(b:ℚ)^3 := by exact_mod_cast he
  have hm : (1:ℤ)= -1 := by
    refine (rational (s:=1) (u:=(b:ℚ)/c^2) (v:=(a:ℚ)/c^3)
      (Or.inl rfl) (by positivity) (by positivity) ?_).1
    push_cast
    field_simp
    linarith
  omega

theorem six : Covers 2 3 6 :=
  even_cases (by decide) plus minus (by decide +kernel) (by decide +kernel)

theorem every_sixth {n : ℕ} (hn : 6∣n) : Covers 2 3 n := six.mult3 hn

theorem unit (a b : ℕ) (hp : Primitive (a^2) (b^3) 1) : Listed (a^2) (b^3) 1 := by
  simpa only [one_pow] using six a b 1 (by simpa only [one_pow] using hp)

end FC.Mordell
#print axioms FC.Mordell.rational
#print axioms FC.Mordell.six
#print axioms FC.Mordell.every_sixth
#print axioms FC.Mordell.unit
