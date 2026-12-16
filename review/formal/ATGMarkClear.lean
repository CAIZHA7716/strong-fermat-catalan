import ATGMarkLayer
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! At a rank-two step the first row can always be cleared by an integral determinant-one column change. The same change acts invertibly on the actual symmetric columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix

variable {A L E : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}
variable {p : Place A L v} {B P : Two A} {D : Two L}

theorem columns_unimod (n : ℕ) (B : Two A) (ω : A) (hp : P.det=1) :
    columns n (B*P) ω = columns n B ω := by
  have hh : P * adjugate P=1 := by rw [mul_adjugate,hp,one_smul]
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨ρ n P *ᵥ u,by rw [column,column,ρ_mul,mulVec_mulVec]⟩
  rintro ⟨u,rfl⟩
  refine ⟨ρ n (adjugate P) *ᵥ u,?_⟩
  rw [column,column,mulVec_mulVec,←ρ_mul,mul_assoc,hh,mul_one]

theorem low_ratio {x y : E} (p : Place A L v) (h : v x≤v y) :
    ∃ d : A, x*p.e.θ d=y := by
  by_cases hx : x=0
  · have hy : y=0 := by
      by_contra hne
      obtain ⟨r,hr⟩ := Jet.finite v hne
      rw [hx,v.map_zero,show v y=↑r from hr] at h
      exact WithTop.coe_ne_top (top_unique h)
    exact ⟨0,by simp [hy]⟩
  obtain ⟨m,hm⟩ := Jet.finite v hx
  have hy : Ge v y m := (show v x=↑m from hm).symm.le.trans h
  have hdiv : Ge v (y/x) 0 := by
    rw [div_eq_mul_inv]
    simpa only [add_neg_cancel] using hy.mul hm.inv.ge
  obtain ⟨d,hd⟩ := p.e.lift _ hdiv
  exact ⟨d,by rw [hd,mul_div_cancel₀ _ hx]⟩

theorem clear_exists (p : Place A L v) (D : Two L) :
    ∃ P : Two A, P.det=1 ∧ p.θ ((D * P.map p.σ) 0 1)=0 := by
  rcases le_total (v (p.θ (D 0 0))) (v (p.θ (D 0 1))) with h|h
  · obtain ⟨d,hd⟩ := low_ratio p h
    refine ⟨!![1,-d;0,1],by simp [det_fin_two],?_⟩
    simp [Matrix.mul_apply,Fin.sum_univ_two,p.compat,hd]
  obtain ⟨d,hd⟩ := low_ratio p h
  refine ⟨!![0,-1;1,d],by simp [det_fin_two],?_⟩
  simp [Matrix.mul_apply,Fin.sum_univ_two,p.compat,hd]

theorem det_unimod (p : Place A L v) (D : Two L) (hp : P.det=1) :
    (D*P.map p.σ).det=D.det := by
  rw [det_mul,←RingHom.mapMatrix_apply,←RingHom.map_det,hp,map_one,mul_one]

theorem diag_split {z : ℝ} (h : p.θ (D 0 1)=0) (hd : Eqv v (p.θ D.det) z) :
    ∃ x y, Eqv v (p.θ (D 0 0)) x ∧ Eqv v (p.θ (D 1 1)) y ∧ x+y=z := by
  rw [det_fin_two,map_sub,map_mul,map_mul,h,zero_mul,sub_zero] at hd
  obtain ⟨x,hx⟩ := Jet.finite v (left_ne_zero_of_mul hd.ne)
  obtain ⟨y,hy⟩ := Jet.finite v (right_ne_zero_of_mul hd.ne)
  exact ⟨x,y,hx,hy,(hx.mul hy).unique hd⟩

theorem exchange_det [IsDomain L] (h : p.θ (D 0 1)=0) :
    ∃ W : Two L, D*dil p.π=dil p.π*W ∧ W.det=D.det := by
  obtain ⟨W,hw⟩ := exchange ((p.ker _).mp h)
  refine ⟨W,hw,?_⟩
  have hh := congrArg Matrix.det hw
  rw [det_mul,det_mul,mul_comm D.det] at hh
  exact (mul_left_cancel₀ (by simpa [dil,det_fin_two] using p.regular :
    (dil p.π).det≠0) hh).symm

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.columns_unimod
#print axioms FC.Fibre.ATG.H.Power.clear_exists
#print axioms FC.Fibre.ATG.H.Power.exchange_det
