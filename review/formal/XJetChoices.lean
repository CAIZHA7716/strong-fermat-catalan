import XJetChoiceBase
import XJetGlobal

/-! Individual legal X columns suffice. The selected raw value is one
of the actual computations, and the same selected function is used for
the full homogeneous height inequality for each mark. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.X
open Jet Gain Mark Spectral

variable {K : Type} [Field K] {n A B C q : ℕ}

def menu (A q : ℕ) : Choice.Menu :=
  fun l r => 3+e₂ q≤ν q A ∧ r=weight q (ν q A) l

theorem finite_menu (A q : ℕ) : Choice.FiniteMenu (menu A q) := by
  intro l
  exact (Set.finite_singleton (weight q (ν q A) l)).subset fun _ h => h.2

def Orbit.data (r : Orbit K A B C) : EisenRows K Index :=
  ⟨r.ζ,fun i => (r.point i).lam,fun i => (r.point i).μ,r.hz⟩

def Orbit.system (r : Orbit K A B C) (s : PlacesData K A B) (he : C.primeFactors ⊆ s.p.S)
    (raw : Index → ℕ → ℕ → ℝ) : AllSystem K A B C where
  r := r
  p := s.p
  extra := he
  v := s.v
  atPrime := s.normalized
  positive := s.positive
  places := s.embeddings
  emb := s.emb
  weight := s.weight
  nonneg := s.nonneg
  mass := s.mass
  raw := raw

namespace Orbit
variable [CharZero K] (r : Orbit K A B C) (s : PlacesData K A B)

theorem nonzero (h : Input n A B C) (i : Index) : r.data.R i≠0 := by
  let p := r.point i
  intro e
  apply (p.p.sides h).1
  rw [←p.hm,show p.μ=0 from e];norm_num

theorem ratio (h : Input n A B C) (i : Index) : r.data.U i=(r.point i).U := by
  exact mul_div_cancel_left₀ _ (r.nonzero h i)

theorem sample (h : Input n A B C) (i : Index) (hq : q.Prime) (t : ℕ)
    {E : Type} [Field E] {j : Lift (s.v q t) E} {g : ℝ}
    (hr : Columns j f q r.data.z (r.data.z^2) (r.data.U i) (menuAt s (menu A) q) g) :
    (r.point i).Sample (s.v q t) q g := by
  rw [r.ratio h i] at hr
  refine ⟨E,_,j,fun _ => hr.zero,?_⟩
  intro ha _ _
  refine ⟨fun _ => hr.zero,?_⟩
  intro l _ y hy hv
  have hp : q∈s.p.S := by
    have hn : ν q A≠0 := by linarith only [ha,Octic.e_nonneg q]
    exact s.p.left (Nat.mem_primeFactors.mpr ⟨hq,Octic.m_ne hn,h.hp.1.ne'⟩)
  obtain ⟨_,_,hc,hw⟩ := rows ha l
  apply hr.pos l y _ hy (hv.down hc) hw
  rw [menuAt,ite_eq_left hp]
  exact ⟨ha,rfl⟩

theorem selectColumns (h : Input n A B C) (he : C.primeFactors ⊆ s.p.S)
    (src : r.data.source s f (menu A) (fun _ => False)) :
    ∃ raw, (r.system s he raw).localData ∧ (r.system s he raw).spectral := by
  obtain ⟨raw,hL,hS⟩ := r.data.picks s f (menu A) (fun _ => False)
    (r.nonzero h) Positive.supported_f (finite_menu A) src
  let S := r.system s he raw
  refine ⟨raw,?_,?_⟩
  · intro i q hq t ht
    obtain ⟨E,inst,j,hj⟩ := hL q hq t ht
    exact r.sample s h i hq t (hj i).1
  · intro i hi
    have hx : Tail.Irrational r.data.z (r.data.U i) := by rw [r.ratio h i];exact hi
    have ht := hS i hx
    have ho : Tail.sumAll s.p (r.data.row s i)=total s.p (r.data.row s i) := by
      apply sum_of_support
      intro q hq hh t ht
      obtain ⟨ha,hc,_,h₃⟩ := S.outside h hq hh
      exact (r.point i).outside h (s.normalized q hq t ht) ha hc h₃
    rw [EisenRows.whole,ho] at ht
    exact ht

end Orbit

def ChoiceSource : Prop := ∀ n A B C, Input n A B C → ∀ r : Orbit ℂ A B C, r.p.i=Complex.I →
  (∀ i, ¬RationalPoint r.ζ (r.point i).U) →
  ∃ (L : Subfield ℂ) (u : Orbit L A B C) (s : PlacesData L A B) (he : C.primeFactors ⊆ s.p.S),
    (u.system s he 0).anchored r ∧ u.data.source s f (menu A) (fun _ => False)

theorem chooseAll (src : ChoiceSource) : AllSource := by
  intro n A B C h r hi hn
  obtain ⟨L,u,s,he,ha,hc⟩ := src n A B C h r hi hn
  obtain ⟨raw,hl,hs⟩ := u.selectColumns s h he hc
  exact ⟨L,u.system s he raw,ha,hl,hs⟩

theorem ofChoice (src : ChoiceSource) : Source := ofAll (chooseAll src)
theorem readChoice (src : ChoiceSource) : Cubic.SourceX := readAll (chooseAll src)

end FC.Fibre.X
#print axioms FC.Fibre.X.Orbit.selectColumns
#print axioms FC.Fibre.X.ofChoice
#print axioms FC.Fibre.X.readChoice
