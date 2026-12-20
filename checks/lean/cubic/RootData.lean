import Branches
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Basic

namespace SFC3.Root
variable {a b N T x y h : ℤ}

def P (T b : ℤ) := T^2+b
def S (T b : ℤ) := T^2+4*b

theorem identities (eq : a^2+b^3 = N) (rt : T^3+3*b*T = 2*a) :
    (P T b)^2*S T b = 4*N ∧ 4*P T b-S T b = 3*T^2 ∧ S T b-P T b = 3*b := by
  unfold P S
  refine ⟨?_,by ring,by ring⟩
  linear_combination (T^3+3*b*T+2*a)*rt + 4*eq

theorem odd_b (cop : Int.gcd a b = 1) (rt : T^3+3*b*T = 2*a) : ¬ 2 ∣ b := by
  rintro ⟨v,hv⟩
  have he : 2 ∣ T^3 := ⟨a-3*v*T,by linear_combination rt - 3*T*hv⟩
  obtain ⟨u,hu⟩ := even_iff_two_dvd.mp ((Int.even_pow.mp (even_iff_two_dvd.mpr he)).1)
  rw [hv,hu] at rt
  have ha : 2 ∣ a := by
    refine ⟨2*u^3+3*v*u,?_⟩
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -rt
  obtain ⟨c,d,hc⟩ := Int.isCoprime_iff_gcd_eq_one.mpr cop
  have hf : (2:ℤ) ∣ 1 := hc ▸ dvd_add (dvd_mul_of_dvd_right ha c)
    (dvd_mul_of_dvd_right (show 2 ∣ b from ⟨v,hv⟩) d)
  exact absurd hf (by decide)

theorem two_cop (hx : ¬2 ∣ x) : IsCoprime 2 x := by
  have h : x%2 = 1 := Int.two_dvd_ne_zero.mp hx
  exact ⟨-(x/2),1,by omega⟩

theorem cop_T (cop : Int.gcd a b = 1) (rt : T^3+3*b*T = 2*a) : IsCoprime T b := by
  have hp := (two_cop (odd_b cop rt)).mul_left (Int.isCoprime_iff_gcd_eq_one.mpr cop)
  exact hp.of_isCoprime_of_dvd_left ⟨T^2+3*b,by linear_combination -rt⟩

theorem gcd_cases (ht : IsCoprime T b) :
    Int.gcd (P T b) (S T b) = 1 ∨ Int.gcd (P T b) (S T b) = 3 := by
  have hc : IsCoprime (P T b) b := by
    obtain ⟨u,v,e⟩ := (show IsCoprime (T^2) b from ht.pow_left)
    refine ⟨u,v-u,?_⟩
    unfold P
    linear_combination e
  have hl := Int.gcd_dvd_left (P T b) (S T b)
  have hr := Int.gcd_dvd_right (P T b) (S T b)
  have hd : (Int.gcd (P T b) (S T b) : ℤ) ∣ 3 := by
    apply (hc.of_isCoprime_of_dvd_left hl).dvd_of_dvd_mul_right
    rw [show 3*b = S T b - P T b by unfold S P;ring]
    exact dvd_sub hr hl
  exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (by exact_mod_cast hd)

theorem split_gcd (hh : h = (Int.gcd x y : ℤ)) (hn : h ≠ 0) :
    ∃ u v : ℤ, x = h*u ∧ y = h*v ∧ IsCoprime u v := by
  obtain ⟨u,hu⟩ : h ∣ x := hh.symm ▸ Int.gcd_dvd_left x y
  obtain ⟨v,hv⟩ : h ∣ y := hh.symm ▸ Int.gcd_dvd_right x y
  refine ⟨u,v,hu,hv,x.gcdA y,x.gcdB y,mul_left_cancel₀ hn ?_⟩
  have e := hh.trans (Int.gcd_eq_gcd_ab x y)
  linear_combination -e - x.gcdA y*hu - x.gcdB y*hv

end SFC3.Root
