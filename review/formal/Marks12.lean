import Marks
import HeightPQ

/-! Six- and twelve-point covers. A rational mark in the reversed
twelve-point estimate forces every prime of odd order on the measured
side to be 3. Here we only require the order 5 consequence. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Mark
open scoped ComplexConjugate

theorem nonrat6 {ζ U : ℂ} {r : ℝ} (hζ : standard ζ) (hr : r≠0)
    (he : U^3*(1-(r:ℂ))=1+r) : ¬RationalPoint ζ U := by
  intro hp
  obtain ⟨hu,hc,_⟩ := trace_of_rational hζ hp
  have hh := congrArg (conj : ℂ → ℂ) he
  simp only [map_mul,map_pow,map_add,map_one,map_sub,Complex.conj_ofReal,hc,inv_pow] at hh
  have hh' := congrArg (fun v : ℂ => U^3*v) hh
  change U^3*((U^3)⁻¹*(1-(r:ℂ)))=U^3*(1+r) at hh'
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 3 hu),one_mul] at hh'
  have h : (r:ℂ)=0 := by
    linear_combination -(1/4)*(1+(r:ℂ))*he - (1/4)*(1-(r:ℂ))*hh'
  exact hr (Complex.ofReal_eq_zero.mp h)

def fiber12 (U j : ℂ) := (U^6-1)^2=4*j*U^6

theorem rational12 {ζ U : ℂ} {j : ℚ} (hζ : standard ζ)
    (hf : fiber12 U j) (hp : RationalPoint ζ U) :
    -1<j ∧ j≤0 ∧ ∃ s : ℚ, -j=3*s^2 := by
  obtain ⟨hu,hc,x,s,hx,hs⟩ := trace_of_rational hζ hp
  have hw := pow_ne_zero 6 hu
  have ht := trace6 hu hx
  have h1 : (x^3-3*x)^2 = 4*(j+1) := by
    apply Rat.cast_injective (α:=ℂ)
    rw [ht]
    push_cast
    unfold fiber12 at hf
    apply mul_left_cancel₀ hw
    rw [mul_add,mul_add, mul_inv_cancel₀ hw]
    linear_combination hf
  have hn := (no_bad_squares x s hs).1
  have h2 : -j=3*(s*(x^2-1)/2)^2 := by
    linear_combination h1/4 + ((x^2-1)^2/4)*hs
  exact ⟨by nlinarith [sq_pos_of_ne_zero hn],by nlinarith [sq_nonneg (s*(x^2-1)/2)],
    _,h2⟩

theorem nonrat12 {ζ U : ℂ} {j : ℚ} (hζ : standard ζ)
    (hf : fiber12 U j) (hj : 1≤|j|) : ¬RationalPoint ζ U := by
  intro hp
  obtain ⟨h1,h2,_⟩ := rational12 hζ hf hp
  rw [abs_of_nonpos h2] at hj
  linarith

theorem odd_order {B C : ℕ} (hb : 0<B) (hc : 0<C) (hcop : B.Coprime C)
    {r : ℚ} (h : (C:ℚ)/B=3*r^2) {p : ℕ} (hp : p∈C.primeFactors)
    (ho : Odd (C.factorization p)) : p=3 := by
  have hden := r.den_pos
  have hne : r≠0 := by
    intro h0
    rw [h0] at h
    have : (0:ℚ)<C/B := by positivity
    linarith
  have hnum : r.num.natAbs≠0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hne)
  have he : (C:ℤ)*(r.den:ℤ)^2=3*(r.num)^2*B := by
    rw [←Rat.num_div_den r] at h
    have h' : (C:ℚ)*(r.den:ℚ)^2=3*(r.num:ℚ)^2*B := by
      field_simp at h
      linarith
    exact_mod_cast h'
  have he' : C*r.den^2=3*r.num.natAbs^2*B := by
    have hh := congrArg Int.natAbs he
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
      show Int.natAbs 3=3 by rfl] using hh
  obtain ⟨pr,hp',_⟩ := Nat.mem_primeFactors.mp hp
  have hB : B.factorization p=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hpb
    exact pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpb hp')
  by_contra hn
  have h3 : Nat.factorization 3 p=0 := by
    rw [Nat.prime_three.factorization,Finsupp.single_apply,ite_eq_right (Ne.symm hn)]
  have hfac := congrArg (fun n : ℕ => n.factorization p) he'
  simp only [Nat.factorization_mul hc.ne' (pow_ne_zero 2 hden.ne'),
    Nat.factorization_mul (show 3*r.num.natAbs^2≠0 by positivity) hb.ne',
    Nat.factorization_mul (by decide : (3:ℕ)≠0) (pow_ne_zero 2 hnum),Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hB,h3] at hfac
  rw [Nat.odd_iff] at ho
  omega

theorem reverse_exception {B C : ℕ} {ζ U : ℂ} {j : ℚ} (hb : 0<B) (hc : 0<C)
    (cop : B.Coprime C) (hζ : standard ζ) (hf : fiber12 U j)
    (hj : |j|=(C:ℚ)/B) (hp : RationalPoint ζ U) : Exceptional C := by
  obtain ⟨_,h2,r,hr⟩ := rational12 hζ hf hp
  rw [abs_of_nonpos h2] at hj
  intro p h h5
  exact odd_order hb hc cop (hj.symm.trans hr) h (by rw [h5];exact ⟨2,rfl⟩)

end FC.Mark
#print axioms FC.Mark.nonrat6
#print axioms FC.Mark.nonrat12
#print axioms FC.Mark.reverse_exception
