import Basis
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic

/- A denominator descent on two pairs of 2-isogenous curves, written
   entirely as identities on rational abscissas. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace FC.Mordell

def curve (a b : ℤ) (x : ℚ) : Prop :=
  ∃ y : ℚ, y^2=x*(x^2+a*x+b)

def clean (x : ℚ) : Prop := ¬(3:ℤ) ∣ x.num

variable {x y : ℚ} {a b p q : ℤ}

theorem clean.nz (hx : clean x) : x≠0 := by
  intro h
  apply hx
  simp [h]

theorem reduced (x : ℚ) : IsCoprime x.num (x.den:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime]
  simpa using x.reduced

theorem coord (x : ℚ) : x*x.den=x.num :=
  (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den : ℚ)≠0)).mp x.num_div_den |>.symm

theorem cop_three (h : ¬(3:ℤ)∣p) (hb : b=3 ∨ b= -3) : IsCoprime p b := by
  have hi : Nat.Coprime p.natAbs 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (by rw [← Int.natCast_dvd]; exact h)).symm
  rw [Int.isCoprime_iff_nat_coprime]
  rcases hb with rfl|rfl <;> exact hi

def quad (a b p q : ℤ) := p^2+a*p*q+b*q^2

theorem cop_quad (a : ℤ) (h : IsCoprime p q) (hp : ¬(3:ℤ)∣p) (hb : b=3 ∨ b= -3) :
    IsCoprime (p*q) (quad a b p q) := by
  apply IsCoprime.mul_left
  · rw [show quad a b p q = b*(q*q)+p*(p+a*q) by unfold quad;ring]
    exact ((cop_three hp hb).mul_right (h.mul_right h)).add_mul_left_right _
  · rw [show quad a b p q = p*p+q*(a*p+b*q) by unfold quad;ring]
    exact (h.symm.mul_right h.symm).add_mul_left_right _

theorem mod_three (p : ℤ) : p^2%3=0 ∧ 3∣p ∨ p^2%3=1 := by
  rw [sq,Int.mul_emod]
  rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with h|h|h <;> rw [h] <;> omega

theorem unit_quad (ha : 3∣a) (hb : 3∣b) (hp : ¬(3:ℤ)∣p) :
    quad a b p q%3=1 := by
  have h := (mod_three p).resolve_left (fun h => hp h.2)
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  rw [show quad (3*i) (3*j) p q = p^2+3*(i*p*q+j*q^2) by unfold quad;ring]
  omega

theorem nonneg (u v w : ℤ) (h : IsCoprime u v) (he : u*v=w^2)
    (hv : v%3=1) : ∃ r : ℤ, u=r^2 := by
  obtain ⟨t,ht|ht⟩ := Int.sq_of_isCoprime h.symm (by rw [mul_comm];exact he : v*u=w^2)
  · obtain ⟨r,hr|hr⟩ := Int.sq_of_isCoprime h he
    · exact ⟨r,hr⟩
    have h0 : 0<v := by have := sq_nonneg t;omega
    have h1 : 0≤u := nonneg_of_mul_nonneg_left (by rw [he]; exact sq_nonneg _) h0
    exact ⟨0,by have := sq_nonneg r; norm_num;omega⟩
  · have := mod_three t;omega

theorem clean.square (hx : clean x) (ha : 3∣a) (hb : b=3 ∨ b= -3) (h : curve a b x) :
    ∃ r : ℚ, x=r^2 := by
  obtain ⟨y,he⟩ := h
  have hsq : IsSquare (x.num*(x.den:ℤ)*quad a b x.num x.den) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨y*x.den^2,?_⟩
    unfold quad
    push_cast
    rw [← coord x,← sq,mul_pow y,he]
    ring
  obtain ⟨w,hw⟩ := hsq
  rw [← sq] at hw
  obtain ⟨r,hr⟩ := nonneg _ _ _ (cop_quad a (reduced x) hx hb) hw
    (unit_quad ha (by rcases hb with rfl|rfl <;> decide) hx)
  have hh : (x.num:ℚ)*x.den=(r:ℚ)^2 := by exact_mod_cast hr
  refine ⟨r/x.den,?_⟩
  have hd : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  rw [div_pow,← hh,← coord x]
  field_simp

end FC.Mordell
#print axioms FC.Mordell.clean.square
