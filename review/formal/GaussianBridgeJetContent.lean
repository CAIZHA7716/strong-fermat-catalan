import GaussianBridgeJetSpectrum
import RowHeight

/-! The true homogeneous row of a Gaussian mark has finite minimum;
outside the support of 2,3,y,z this minimum vanishes. Conjugating the
image of i does not weaken the nonrationality hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.Gauss
open Jet Mark
open scoped ComplexConjugate
variable {K : Type} [Field K] {x y z q : ℕ} {v : Gauss.Val K}

namespace Frame
variable (f : Frame K x z)

def content (v : Gauss.Val K) := (f.valrow v).untop₀

theorem irrational [CharZero K] (hx : 0<x) (hz : 0<z) (φ : K →+* ℂ) :
    ¬RationalPoint (φ f.ζ) (φ f.U) := by
  have hi : (φ f.ι)^2=Complex.I^2 := by
    rw [←map_pow,f.hi,map_neg,map_one,pow_two,Complex.I_mul_I]
  have hζ : standard (φ f.ζ) := by
    apply zeta
    simpa only [map_add,map_one,map_zero,map_pow] using congrArg φ f.hz
  have hu : (φ f.U)^3*(1-φ f.r)=1+φ f.r := by
    simpa only [map_pow,map_mul,map_sub,map_add,map_one] using congrArg φ (f.eqn hz)
  intro hp
  apply nonratG hx hz hζ (r:=φ f.r) _ hu hp
  have he := congrArg φ f.hf
  simp only [B,C,map_pow,map_neg,map_mul,map_add,map_sub,map_natCast] at he
  unfold GaussFiber
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with e|e
  · rwa [e] at he
  · rw [e] at he
    have hh := congrArg (conj : ℂ → ℂ) he
    simpa only [map_mul,map_add,map_neg,map_sub,map_natCast,map_pow,imag_r hζ hu hp,
      Complex.conj_I,neg_neg,neg_sq] using hh

variable [CharZero K]

theorem actual (hz : 0<z) (hv : Gauss.At v q) : f.valrow v=↑(f.content v) := by
  obtain ⟨u,hu⟩ := Jet.finite v (f.m_ne hz)
  change min (v f.X) (v f.Y)=↑((min (v f.X) (v f.Y)).untop₀)
  rw [f.X_eq hz,f.Y_eq hz,a,b,v.map_mul,v.map_mul,min_add_add_left,
    show v f.m=↑u from hu,bottom_eq (normal_at (show Normal v q from hv)) (eisen f.hz),
    ←WithTop.coe_add,WithTop.untop₀_coe]

theorem outside (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (hv : Gauss.At v q) (hy : ¬q∣y^5) (hz : ¬q∣z^6) (h₂ : q≠2) (h₃ : q≠3) :
    f.content v=0 := by
  have hz' := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have hu := (units_BC hp he f.hi hv hy).2
  have hr : 0≤f.content v := by
    have hh := WithTop.coe_le_coe.mp ((row_bound hp he f hv).trans (f.actual hz' hv).le)
    simpa [credit,h₂,hu] using hh
  obtain ⟨_,hc,hv'⟩ := Jets.units hp he f hv hy
  have h2 := Jets.odd_two hv h₂
  have hz0 : ¬q∣z := fun h => hz (h.trans (dvd_pow_self z (by decide)))
  have hzv : Eqv v (z:K) 0 := by
    have hh := hv z hz'
    rw [Nat.factorization_eq_zero_of_not_dvd hz0,Nat.cast_zero] at hh
    exact hh
  have hs : Eqv v (((1+f.r)*(1-f.r))*C x z f.ι) 0 := by
    rw [f.product];simpa using h2.mul (hzv.pow 3)
  have ht : Eqv v ((1+f.r)*(1-f.r)) 0 := by
    rw [←mul_div_cancel_right₀ ((1+f.r)*(1-f.r)) hc.ne]
    simpa using hs.div hc
  have hd := ((val_one v).ge.add hv'.ge)
  obtain ⟨d,hd'⟩ := Jet.finite v (f.signs hz').1
  have hx := ((val_one v).ge.sub hv'.ge)
  obtain ⟨e,he'⟩ := Jet.finite v (f.signs hz').2
  have h₁ := WithTop.coe_le_coe.mp (le_trans hd hd'.le)
  have h₀ := WithTop.coe_le_coe.mp (le_trans hx he'.le)
  have hsum := (hd'.mul he').unique ht
  rw [←f.hm] at he'
  have hm : Eqv v f.m 0 := by
    rw [show e=0 by linarith] at he'
    simpa using he'.root (by decide : 0<3)
  have sc := normal_at (show Normal v q from hv)
  unfold Jet.At at sc
  rw [ite_eq_right h₃] at sc
  have ha : Eqv v ((f.ζ-f.ζ^2)*f.m) 0 := by simpa using ((eisen f.hz).rho sc).mul hm
  have hw := (cube_unit v (eisen f.hz).right).ge
  have hl : Ge v f.X (f.content v) := Eq.trans_le (f.actual hz' hv).symm (min_le_left _ _)
  have hk : Ge v f.Y (f.content v) := Eq.trans_le (f.actual hz' hv).symm (min_le_right _ _)
  have ht' := hk.sub ((hw.mul hl).down (by simp))
  rw [show f.Y-f.ζ^2*f.X=(f.ζ-f.ζ^2)*f.m by unfold Y X;ring] at ht'
  exact le_antisymm (WithTop.coe_le_coe.mp (le_trans ht' ha.le)) hr

end Frame
end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.Frame.irrational
#print axioms FC.Fibre.Gauss.Frame.actual
#print axioms FC.Fibre.Gauss.Frame.outside
