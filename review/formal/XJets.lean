import XJetHeight
import XJetRational

/-! From the original split to the X source. Only the common place
system, single-mark comparisons, and local column readings remain
as hypotheses. A complex orbit and the nonrationality of each mark
are proved here rather than included among the supplied data. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Fibre.X
open Jet Gain Mark Cubic

variable {K : Type} [Field K] {n A B C : ℕ}

theorem param_exists (h : Input n A B C) : ∃ p : Param ℂ A B C, p.i=Complex.I := by
  have hC : (C:ℂ)≠0 := by exact_mod_cast h.positive.2.2.ne'
  have aux : ∃ x : ℂ, Signed x B ∧ Signed ((C:ℂ)-x) A := by
    rcases h.hp.2.2.2.2.2.2 with e|e|e
    · have he : (A:ℂ)+B=C := by exact_mod_cast e
      exact ⟨B,.inl rfl,.inl (by linear_combination -he)⟩
    · have he : (A:ℂ)+C=B := by exact_mod_cast e
      exact ⟨B,.inl rfl,.inr (by linear_combination he)⟩
    · have he : (B:ℂ)+C=A := by exact_mod_cast e
      exact ⟨-(B:ℂ),.inr rfl,.inl (by linear_combination he)⟩
  obtain ⟨x,hb,ha⟩ := aux
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x/(C:ℂ)) (by decide : 0<4)
  have hh : (C:ℂ)*t^4=x := by rw [ht,mul_div_cancel₀ _ hC]
  refine ⟨⟨Complex.I,t,Gauss.i_sq,by rw [hh];exact hb,?_⟩,rfl⟩
  rw [mul_sub,mul_one,hh]
  exact ha

theorem orbit_exists (h : Input n A B C) : ∃ r : Orbit ℂ A B C, r.p.i=Complex.I := by
  obtain ⟨p,hp⟩ := param_exists h
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (by decide : 0<2)
  have hu : ∀ a b, ∃ u : ℂ, u^3=(p.branch a b).R :=
    fun a b => IsAlgClosed.exists_pow_nat_eq _ (by decide)
  have hm : ∀ a b, ∃ m : ℂ, m^3=1-(p.branch a b).t :=
    fun a b => IsAlgClosed.exists_pow_nat_eq _ (by decide)
  choose u hu using hu
  choose m hm using hm
  exact ⟨⟨p,(s-1)/2,by linear_combination (1/4)*hs,u,m,hu,hm⟩,hp⟩

namespace System
variable (s : System K A B C)

def anchored (r : Orbit ℂ A B C) : Prop :=
  ∃ φ : K →+* ℂ, φ s.r.p.i=r.p.i ∧ φ s.r.p.t=r.p.t ∧ φ s.r.ζ=r.ζ ∧
    ∀ a b, φ (s.r.u a b)=r.u a b ∧ φ (s.r.μ a b)=r.μ a b

def localData : Prop := ∀ i, ∀ q∈s.p.S, ∀ t∈s.p.above q,
  (s.r.point i).Sample (s.v q t) q (s.gain i q t)

theorem given [CharZero K] (h : Input n A B C) (hs : s.localData) : Given n A B C := by
  obtain ⟨z,w,hp⟩ := s.r.project (s.emb 0) h
  refine ⟨z,w,hp,s.family h hp,?_⟩
  intro q hq t ht
  change _ ≤ ∑ i,(s.gain (labels i) q t+saved C q (s.row (labels i) q t))
  rw [Equiv.sum_comp labels (fun k => s.gain k q t+saved C q (s.row k q t))]
  exact s.r.localBound h (s.atPrime q hq t ht) (s.p.prime q hq)
    (fun k => s.row k q t) (fun k => s.gain k q t) (fun k => s.actual k q hq t ht)
    (fun k => hs k q hq t ht)

end System

def JetSource : Prop := ∀ n A B C, Input n A B C → ∀ r : Orbit ℂ A B C, r.p.i=Complex.I →
  (∀ i, ¬RationalPoint r.ζ (r.point i).U) →
  ∃ (L : Subfield ℂ) (s : System L A B C), s.anchored r ∧ s.localData

theorem fromJets (src : JetSource) (h : Input n A B C) : Given n A B C := by
  obtain ⟨r,hi⟩ := orbit_exists h
  have hr : ∀ i, ¬RationalPoint r.ζ (r.point i).U :=
    fun i => (r.point i).nonrational (RingHom.id ℂ) h
  obtain ⟨L,s,_,hs⟩ := src n A B C h r hi hr
  exact s.given h hs

theorem ofJets (src : JetSource) : Source := by
  intro n z g d e u v hn hp _ _ hh
  exact fromJets src (split_input hn hp hh)

theorem readJets (src : JetSource) : SourceX := read (ofJets src)

end FC.Fibre.X
#check FC.Fibre.X.ofJets
#print axioms FC.Fibre.X.ofJets
#print axioms FC.Fibre.X.readJets
