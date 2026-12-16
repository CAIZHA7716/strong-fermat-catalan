import ATGMarkClear
import ATGMarkPairing

/-! The rank-two invariant stores actual integral bases and leading factors at every slot. Elementary column changes are simultaneous. Their determinant one preserves all other slot valuations. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix

variable {A L E I : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}
structure System (A L : Type) [CommRing A] [CommRing L] {E : Type} [Field E]
    (v : Val E) (I : Type) where
  q : Contact I
  p : I → Place A L v
  T : I → Two L
  unit : ∀ i, Eqv v ((p i).θ (T i).det) 0
  contact : ∀ i s, i≠s → Eqv v ((p i).e.θ (p s).e.ξ) (q.c i s)

theorem dil_one : dil (1:L)=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dil]

theorem dil_mul (a b : L) : dil a * dil b = dil (a*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dil,Matrix.mul_apply,Fin.sum_univ_two]

theorem det_dil (a : L) : (dil a).det=a := by simp [dil,det_fin_two]

namespace System
variable [Fintype I]

structure State (s : System A L v I) (a m : I → ℕ) (B : Two A) (ω : A) : Prop where
  flag : ∀ i, ∃ D : Two L, s.T i * B.map (s.p i).σ = dil ((s.p i).π^(a i))*D ∧
    Eqv v ((s.p i).θ D.det) (s.q.depth (castOrd a) i)
  mean : ∀ i, ∃ z, (s.p i).Read (m i) ((s.p i).σ ω) z ∧
    Eqv v z (s.q.depth (castOrd m) i)

variable {s : System A L v I} {a m : I → ℕ} {B P : Two A} {ω : A}

theorem initial (s : System A L v I) : s.State (fun _ => 0) (fun _ => 0) 1 1 := by
  constructor
  · intro i
    refine ⟨s.T i,?_,?_⟩
    · rw [←RingHom.mapMatrix_apply,map_one,pow_zero,dil_one,mul_one,one_mul]
    simpa [Contact.depth,castOrd] using s.unit i
  intro i
  exact ⟨1,⟨1,by simp,by simp⟩,by simp [Eqv,Contact.depth,castOrd]⟩

theorem State.rebase (h : s.State a m B ω) (hp : P.det=1) :
    s.State a m (B*P) ω := by
  refine ⟨?_,h.mean⟩
  intro i
  obtain ⟨D,hD,hv⟩ := h.flag i
  refine ⟨D*P.map (s.p i).σ,?_,by rw [det_unimod _ _ hp];exact hv⟩
  rw [Matrix.map_mul,←mul_assoc,hD,mul_assoc]

theorem State.prepare (h : s.State a m B ω) (i : I) :
    ∃ P : Two A, P.det=1 ∧ ∃ r : Step (s.p i) (s.T i) (a i) (m i) (B*P) ω,
      r.x+r.y=s.q.depth (castOrd a) i ∧ r.c=s.q.depth (castOrd m) i := by
  obtain ⟨D,hD,hv⟩ := h.flag i
  obtain ⟨Z,hZ,hz⟩ := h.mean i
  obtain ⟨P,hP,hp⟩ := clear_exists (s.p i) D
  obtain ⟨x,y,hx,hy,he⟩ := diag_split hp (z:=s.q.depth (castOrd a) i)
    (by rw [det_unimod _ _ hP];exact hv)
  refine ⟨P,hP,⟨D*P.map (s.p i).σ,Z,x,y,s.q.depth (castOrd m) i,?_,hZ,hp,hx,hy,hz⟩,
    he,rfl⟩
  rw [Matrix.map_mul,←mul_assoc,hD,mul_assoc]

variable [DecidableEq I]

theorem State.raise (h : s.State a m B ω) (t : I) :
    s.State a (bump m t) B (ω*(s.p t).e.ξ) := by
  refine ⟨h.flag,?_⟩
  intro i
  obtain ⟨Z,hZ,hz⟩ := h.mean i
  rw [s.q.depth_bump,map_mul,bump]
  by_cases he : i=t
  · subst t
    rw [s.q.self,add_zero,ite_eq_left rfl]
    have hξ : (s.p i).Read 1 ((s.p i).σ (s.p i).e.ξ) 1 :=
      ⟨1,by rw [pow_one,mul_one],map_one _⟩
    exact ⟨Z,by simpa only [mul_one] using hZ.mul hξ,hz⟩
  rw [ite_eq_right he,add_zero]
  have hh := hZ.right ((s.p i).σ (s.p t).e.ξ)
  rw [(s.p i).compat] at hh
  exact ⟨_,hh,hz.mul (s.contact i t he)⟩

theorem State.increase [IsDomain L] (h : s.State a m B ω) (t : I)
    (r : Step (s.p t) (s.T t) (a t) (m t) B ω)
    (hv : r.x+r.y=s.q.depth (castOrd a) t) :
    s.State (bump a t) m (B*dil (s.p t).e.ξ) ω := by
  refine ⟨?_,h.mean⟩
  intro i
  rw [s.q.depth_bump,Matrix.map_mul,dil_map,←mul_assoc,bump]
  by_cases he : i=t
  · subst t
    obtain ⟨D,hD,hd⟩ := exchange_det r.clear
    refine ⟨D,?_,?_⟩
    · rw [ite_eq_left rfl,r.factor,mul_assoc,hD,←mul_assoc,dil_mul,pow_succ]
    rw [hd,s.q.self,add_zero,←hv,det_fin_two,map_sub,map_mul,map_mul,r.clear,
      zero_mul,sub_zero]
    exact r.first.mul r.last
  obtain ⟨D,hD,hd⟩ := h.flag i
  refine ⟨D*dil ((s.p i).σ (s.p t).e.ξ),?_,?_⟩
  · rw [ite_eq_right he,add_zero,hD,mul_assoc]
  rw [det_mul,det_dil,map_mul,(s.p i).compat]
  exact hd.mul (s.contact i t he)

end System

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.System.State.prepare
#print axioms FC.Fibre.ATG.H.Power.System.State.raise
#print axioms FC.Fibre.ATG.H.Power.System.State.increase
