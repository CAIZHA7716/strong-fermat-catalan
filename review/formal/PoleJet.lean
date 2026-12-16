import Contract

/-! Derivative bounds for individual roots at a pole. Both formulas
use the order of 64 and work in residue characteristic two or three.
The constants in the argument are rational, including the signed ratio. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E]
    {v : Val K} {j : Lift v E} {x : K} {a b m : ℝ}

structure Scale (v : Val K) (a b : ℝ) : Prop where
  two : Eqv v 2 a
  three : Eqv v 3 b
  ha : 0≤a
  hb : 0≤b
  sum : a+b≤1

def At (v : Val K) (p : ℕ) := Scale v (if p=2 then 1 else 0) (if p=3 then 1 else 0)

theorem Scale.nine (s : Scale v a b) : Eqv v 9 (2*b) := by
  simpa only [show (3:K)^2=9 by norm_num,Nat.cast_ofNat] using s.three.pow 2

theorem Scale.c64 (s : Scale v a b) : Eqv v 64 (6*a) := by
  simpa only [show (2:K)^6=64 by norm_num,Nat.cast_ofNat] using s.two.pow 6

theorem Scale.six (s : Scale v a b) : Eqv v ((6:ℕ):K) (a+b) := by
  simpa only [show (2:K)*3=6 by norm_num,Nat.cast_ofNat] using s.two.mul s.three

theorem Scale.eighteen (s : Scale v a b) : Eqv v ((18:ℕ):K) (a+2*b) := by
  simpa only [show (2:K)*9=18 by norm_num,Nat.cast_ofNat] using s.two.mul s.nine

variable [CharZero K]

theorem fibre_ne {J : K} (hf : Poles.fibre (x^6) J) : x≠0 := by
  rintro rfl
  norm_num [Poles.fibre] at hf

def PoleSmall (j : Lift v E) (x : K) (a b m : ℝ) : Prop :=
  Eqv v x ((2*b+(m-6*a)/3)/6) ∧ Log j x (-1-(a+2*b))

def PoleLarge (j : Lift v E) (x : K) (a b m : ℝ) : Prop :=
  Eqv v x⁻¹ ((m-6*a)/6) ∧ Log j x⁻¹ (-1-(a+b))

theorem pole {u : ℚ} (s : Scale v a b) (r : RationalLaw j) (hm : 13≤m)
    (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (x^6) (u:K)) :
    PoleSmall j x a b m ∨ PoleLarge j x a b m := by
  have hu : u≠0 := by intro h;apply hp.ne;rw [h,Rat.cast_zero]
  have hx := fibre_ne hf
  obtain ⟨d,hd⟩ := finite v hx
  have hw := hd.pow 6
  rw [Nat.cast_ofNat] at hw
  have ha := s.ha
  have hb := s.hb
  have hs := s.sum
  have h := Poles.profile v hf (show v (u:K)=↑(-m) from hp)
    (show v (x^6)=↑(6*d) from hw) (show v 9=↑(2*b) from s.nine) (show v 64=↑(6*a) from s.c64)
    (by linarith) (by linarith)
  rcases h with h|h
  · left
    have h₁ : d=(2*b+(m-6*a)/3)/6 := by linarith
    obtain ⟨hr,hr'⟩ := rational_small r hu
    refine ⟨h₁ ▸ hd,contraction hx (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hp.ne))
      (by norm_num : (1:K)/9≠0) s.eighteen (by linarith) hr hr' ?_ ?_ (small_equation hp.ne hf)⟩
    · exact hw.ge.down (by linarith)
    · exact (hw.mul ((val_one v).div s.nine)).ge.down (by linarith)
  · right
    have h₁ : -d=(m-6*a)/6 := by linarith
    obtain ⟨hr,hr'⟩ := rational_large r hu
    have hv := hd.inv.pow 6
    rw [Nat.cast_ofNat] at hv
    refine ⟨h₁ ▸ hd.inv,contraction (inv_ne_zero hx)
      (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hp.ne))
      (by norm_num : (9:K)≠0) s.six (by linarith) hr hr' ?_ ?_ (large_equation hx hp.ne hf)⟩
    · exact hv.ge.down (by linarith)
    · exact (hv.mul s.nine).ge.down (by linarith)

end FC.Jet
#print axioms FC.Jet.pole
