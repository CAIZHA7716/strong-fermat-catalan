import ATGMarkState

/-! The scalar contact functional is an invariant of the two actual kernel evolutions. It is valid even when common layers are interspersed with rank-two layers. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix

variable {A L E I : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}

def Step.rank {p : Place A L v} {T : Two L} {j k : ℕ} {B : Two A} {ω : A}
    (r : Step p T j k B ω) : Step p T j 0 B 1 :=
  ⟨r.D,1,r.x,r.y,0,r.factor,⟨1,by simp,by simp⟩,r.clear,r.first,r.last,by simp [Eqv]⟩

theorem Step.rank_run [IsDomain L] {p : Place A L v} {T : Two L} {j k : ℕ}
    {B : Two A} {ω : A} (r : Step p T j k B ω) (d : ℝ) :
    Runs (columns 1 B 1) (degree 1 p T j 0 d 1) (columns 1 (B*dil p.e.ξ) 1) (d*r.x) := by
  have h := r.rank.degree_run 1 d
  convert h using 1
  simp only [Step.rank,Sym.J,Sym.rank,Nat.cast_one]
  ring

namespace System
variable [Fintype I] [DecidableEq I] (s : System A L v I)
variable {a m : I → ℕ} {n : ℕ}
def expected (n : ℕ) (a m : I → ℕ) (V : ℝ) :=
  Sym.J n*(V-s.q.scalar (castOrd a)/2)+Sym.rank n*s.q.scalar (mean n a m)

theorem add_degree (i : I) (n : ℕ) (a m : I → ℕ) (x V : ℝ) :
    s.expected n (bump a i) m (V+s.q.d i*x)=
      s.expected n a m V+s.q.d i*(
       Sym.J n*(x-s.q.depth (castOrd a) i/2)+
       Sym.rank n*(n/2:ℝ)^2*s.q.depth (castOrd a) i+
       Sym.rank n*(n/2:ℝ)*s.q.depth (castOrd m) i) := by
  rw [expected,expected,mean_bump,cast_bump,s.q.scalar_add,s.q.scalar_add,s.q.depth_mean]
  ring

theorem add_scalar (i : I) (n : ℕ) (a m : I → ℕ) (V : ℝ) :
    s.expected n a (bump m i) V=s.expected n a m V+
      s.q.d i*(Sym.rank n*(s.q.depth (castOrd m) i+
        (n/2:ℝ)*s.q.depth (castOrd a) i)) := by
  rw [expected,expected,mean_raise,s.q.scalar_add,s.q.depth_mean]
  ring

abbrev Program (A L : Type) [CommRing A] [CommRing L] {E : Type} [Field E]
    (v : Val E) (n : ℕ) := List (Request A L v (Vec n A))

def Valid (n : ℕ) (a m : I → ℕ) (r : Program A L v 1) (z : Program A L v n) :=
  ∃ (B : Two A) (ω : A) (V : ℝ),s.State a m B ω ∧
    Runs Set.univ r (columns 1 B 1) V ∧
    Runs Set.univ z (columns n B ω) (s.expected n a m V)

theorem free (n : ℕ) : columns n (1 : Two A) 1 = Set.univ := by
  have he : column n (1 : Two A) 1 = id := by
    funext u
    rw [column,ρ_one,one_mulVec,one_smul];rfl
  rw [columns,he,Set.range_id]

omit [DecidableEq I] in
theorem initial_valid (n : ℕ) : s.Valid n (fun _ => 0) (fun _ => 0) [] [] := by
  refine ⟨1,1,0,s.initial,?_,?_⟩
  · rw [free];exact Runs.nil _
  rw [free]
  have he : s.expected n (fun _ => 0) (fun _ => 0) 0=0 := by
    unfold expected mean castOrd
    simp [Contact.empty]
  rw [he]
  exact Runs.nil _

variable {s} [IsDomain L] {r : Program A L v 1} {z : Program A L v n}

theorem Valid.add (h : s.Valid n a m r z) (i : I) :
    s.Valid n (bump a i) m
      (r++degree 1 (s.p i) (s.T i) (a i) 0 (s.q.d i) 1)
      (z++degree n (s.p i) (s.T i) (a i) (m i) (s.q.d i) n) := by
  obtain ⟨B,ω,V,hs,h₁,h₂⟩ := h
  obtain ⟨P,hP,u,hu,hc⟩ := hs.prepare i
  have h₃ := (hs.rebase hP).increase i u hu
  rw [←columns_unimod 1 B 1 hP] at h₁
  rw [←columns_unimod n B ω hP] at h₂
  refine ⟨_,_,_,h₃,h₁.append (u.rank_run _),?_⟩
  have hh := h₂.append (u.degree_run n (s.q.d i))
  rw [s.add_degree,←hu,←hc]
  exact hh

theorem Valid.raise (h : s.Valid n a m r z) (i : I) :
    s.Valid n a (bump m i) r
      (z++rows n (s.p i) (s.T i) (a i) (m i) (s.q.d i) 0 0) := by
  obtain ⟨B,ω,V,hs,h₁,h₂⟩ := h
  obtain ⟨P,hP,u,hu,hc⟩ := hs.prepare i
  have h₃ := hs.raise i
  rw [←columns_unimod n B ω hP] at h₂
  refine ⟨_,_,_,h₃,h₁,?_⟩
  have hh := h₂.append (u.scalar_run n (s.q.d i))
  rw [s.add_scalar,←hu,←hc,←columns_unimod n B (ω*(s.p i).e.ξ) hP]
  exact hh

end System

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.System.Valid.add
#print axioms FC.Fibre.ATG.H.Power.System.Valid.raise
