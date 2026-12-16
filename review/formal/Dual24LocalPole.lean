import PoleJet

/-! Work directly with W = T². Neither pole estimate assumes that T is a cube. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Dual24Local
open Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {x k r : K} {a b e m : ℝ}

/-- This lemma requires only that the constants have rational log bound
and that both perturbations have value at least e+1. -/
theorem quadratic_contraction {n : ℕ} (hx : x≠0) (hk : k≠0) (hr : r≠0)
    (hN : Eqv v (n:K) e) (he : 0≤e) (hK : Log j k (-1)) (hR : Log j r (-1))
    (hu : Ge v (x^2) (e+1)) (hw : Ge v (x^2*r) (e+1))
    (eq : x^n=k*(1-x^2)*(1-x^2*r)^3) : Log j x (-1-e) := by
  apply Log.improve
  intro d hd hh
  let t := min (-1) (e+1+d)
  have ht : t≤-1 := min_le_left _ _
  have ht0 : t≤0 := by linarith only [ht]
  have ht' : t≤e+1+d := min_le_right _ _
  have ha : 0<e+1 := by linarith
  have hv := hh.repeat_pow hx (by linarith) 2
  have hv' := hv.mul (hR.down (by linarith only [he,hd])) (pow_ne_zero 2 hx) hr (by linarith)
  have h₁ := hv.one_sub hu ha ht0 ht'
  have h₂ := hv'.one_sub hw ha ht0 ht'
  have hne := (hu.one_sub ha).ne
  have hne' := (hw.one_sub ha).ne
  have hn : Log j (x^n) t := by
    rw [eq]
    exact ((hK.down ht).mul h₁ hk hne ht0).mul (h₂.repeat_pow hne' ht0 3)
      (mul_ne_zero hk hne) (pow_ne_zero 3 hne') ht0
  refine ⟨t-e,?_,hn.root hx hN ht0⟩
  apply lt_sub_iff_add_lt.mpr
  exact lt_min (by linarith) (by linarith)

section
variable [CharZero K] {J : K}

theorem square_small (hj : J≠0) (h : Poles.fibre (x^2) J) :
    x^6= (-(9:K)^3/(64*J))*(1-x^2)*(1-x^2*(1/9))^3 := by
  unfold Poles.fibre at h
  field_simp
  linear_combination -h

theorem square_large (hx : x≠0) (hj : J≠0) (h : Poles.fibre (x^2) J) :
    (x⁻¹)^2= (-(1:K)/(64*J))*(1-(x⁻¹)^2)*(1-(x⁻¹)^2*9)^3 := by
  unfold Poles.fibre at h
  field_simp
  linear_combination -h

end

variable [CharZero K]

theorem square_ne {J : K} (hf : Poles.fibre (x^2) J) : x≠0 := by
  rintro rfl
  norm_num [Poles.fibre] at hf

def PoleSmall (j : Lift v E) (x : K) (a b m : ℝ) : Prop :=
  Eqv v x ((2*b+(m-6*a)/3)/2) ∧ Log j x (-1-(a+b))

def PoleLarge (j : Lift v E) (x : K) (a m : ℝ) : Prop :=
  Eqv v x⁻¹ ((m-6*a)/2) ∧ Log j x⁻¹ (-1-a)

theorem pole_square {u : ℚ} (s : Scale v a b) (r : RationalLaw j) (hm : 13≤m)
    (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (x^2) (u:K)) :
    PoleSmall j x a b m ∨ PoleLarge j x a m := by
  have hu : u≠0 := by intro h;apply hp.ne;rw [h,Rat.cast_zero]
  have hx := square_ne hf
  obtain ⟨d,hd⟩ := finite v hx
  have hw := hd.pow 2
  rw [Nat.cast_ofNat] at hw
  have ha := s.ha
  have hb := s.hb
  have hs := s.sum
  have h := Poles.profile v hf (show v (u:K)=↑(-m) from hp)
    (show v (x^2)=↑(2*d) from hw) (show v 9=↑(2*b) from s.nine) (show v 64=↑(6*a) from s.c64)
    (by linarith) (by linarith)
  rcases h with h|h
  · left
    have h₁ : d=(2*b+(m-6*a)/3)/2 := by linarith
    obtain ⟨hr,hr'⟩ := rational_small r hu
    refine ⟨h₁ ▸ hd,quadratic_contraction hx (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hp.ne))
      (by norm_num : (1:K)/9≠0) s.six (by linarith) hr hr' ?_ ?_ (square_small hp.ne hf)⟩
    · exact hw.ge.down (by linarith)
    · exact (hw.mul ((val_one v).div s.nine)).ge.down (by linarith)
  · right
    have h₁ : -d=(m-6*a)/2 := by linarith
    obtain ⟨hr,hr'⟩ := rational_large r hu
    have hv := hd.inv.pow 2
    rw [Nat.cast_ofNat] at hv
    refine ⟨h₁ ▸ hd.inv,quadratic_contraction (inv_ne_zero hx)
      (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hp.ne))
      (by norm_num : (9:K)≠0) (show Eqv v ((2:ℕ):K) a by simpa using s.two) (by linarith) hr hr' ?_ ?_ (square_large hx hp.ne hf)⟩
    · exact hv.ge.down (by linarith)
    · exact (hv.mul s.nine).ge.down (by linarith)

end FC.Dual24Local
#print axioms FC.Dual24Local.pole_square
