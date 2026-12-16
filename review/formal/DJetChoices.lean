import DJetSelection

/-! D comparison on a selected single column at each place. The
height before truncation uses the complete homogeneous row. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.D
open Jet Gain Spectral

namespace Root
variable {K : Type} [Field K] {A B C : ℕ}
  (r : D.Root K B C) (p : PlacesData K B C) (extra : A.primeFactors⊆p.p.S)

def system (raw : ℕ → ℕ → ℝ) : D.System K A B C where
  r := r
  p := p.p
  extra := extra
  v := p.v
  atPrime := p.normalized
  positive := p.positive
  embeddings := p.embeddings
  emb := p.emb
  weight := p.weight
  nonneg := p.nonneg
  mass := p.mass
  raw := raw

theorem selectColumns [CharZero K] (h : D.Input A B C) (src : r.available p) :
    ∃ raw, (r.system p extra raw).localData ∧ (r.system p extra raw).spectral := by
  obtain ⟨value,hL,hS⟩ := src
  choose pick hpick using r.chooseAt p h hL
  let raw := evaluated value pick ()
  let s := r.system p extra raw
  refine ⟨raw,fun q hq t ht => (hpick q t hq ht).2,?_⟩
  intro hnr
  have hn : ∀ i, r.data.R i≠0 := by
    intro i
    change r.R≠0
    intro hh
    have hy : r.Y=0 := by rw [Y,←r.hr,hh];norm_num
    have h₀ := r.product h
    rw [hy,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at h₀
    exact h.hp.1.ne' (by exact_mod_cast h₀)
  have hp := r.data.permit p (menu B C) (free C) hn () pick
    (fun q hq t ht => (hpick q t hq ht).1)
  have hh := hS () hnr pick hp
  have ho : Tail.sumAll p.p (r.data.row p ())=total p.p (r.data.row p ()) := by
    apply sum_of_support
    intro q hq hout t ht
    obtain ⟨ha,_,_,_,h3⟩ := s.outside h hq hout
    exact r.outside h (p.normalized q hq t ht) h3 ha
  rw [EisenRows.whole,ho] at hh
  exact hh

end Root

def ChoiceSource : Prop := ∀ A B C : ℕ, D.Input A B C → A<C →
  ∃ (L : Subfield ℂ) (r : D.Root L B C) (p : PlacesData L B C),
    A.primeFactors ⊆ p.p.S ∧ r.available p

theorem chooseAll (src : ChoiceSource) : JetSource := by
  intro A B C h ha
  obtain ⟨L,r,p,he,hs⟩ := src A B C h ha
  obtain ⟨raw,hl,hr⟩ := r.selectColumns p he h hs
  exact ⟨L,r.system p he raw,hl,hr⟩

theorem ofChoice (src : ChoiceSource) : OuterD := ofJets (chooseAll src)
theorem readChoice (src : ChoiceSource) : Cubic.SourceD := readJets (chooseAll src)

end FC.Fibre.D
#print axioms FC.Fibre.D.Root.selectColumns
#print axioms FC.Fibre.D.ofChoice
#print axioms FC.Fibre.D.readChoice
