import OcticJetSelection

/-! Use only the real single-column values and a comparison for a
legal function of places. Repeat for each of the eight marks. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Octic
open Jet Gain Spectral Mark

variable {K : Type} [Field K] {x z B : ℕ} {U : ℂ} {hz : 0<z}

namespace Root
variable (r : Root K B z) (p : PlacesData K B (z^4))

def row (q t : ℕ) := r.content (p.v q t)
def whole [CharZero K] :=
  (∑ k∈p.embeddings, p.weight k * r.infinity (p.emb k))-Tail.sumAll p.p (r.row p)

def permitted (pick : ℕ → ℕ → Index K) := ∀ q, Nat.Prime q → ∀ t∈p.p.above q,
  let a := pick q t
  r.request p q t a ∧ Ge (p.v q t) (chart a) 0 ∧ 0≤weight B q a ∧
    (q∉p.p.S → weight B q a=0) ∧ Coordinates r.X r.Y (chart a) (fee a)

def evaluated (value : Evaluator K) (pick : ℕ → ℕ → Index K) (q t : ℕ) :=
  value q t (pick q t)

variable [CharZero K]

def comparison (value : Evaluator K) :=
  (∀ φ : K →+* ℂ, ¬r.rational φ) → ∀ pick, r.permitted p pick →
    FeeBridge.AllPrimes p.p f3 (evaluated value pick) (r.whole p)

def available := ∃ value, r.single p value ∧ r.comparison p value

theorem selectColumns (h : Input x z B) (hb : ∀ q, m q B≠0 → 7≤m q B)
    (src : r.available p) :
    ∃ raw, (∀ q, Nat.Prime q → ∀ t∈p.p.above q,
      r.Sample (p.v q t) q (FeeBridge.perUnit f3 raw q t)) ∧
    ((∀ φ : K →+* ℂ, ¬r.rational φ) → FeeBridge.AllPrimes p.p f3 raw (r.whole p)) := by
  obtain ⟨value,hL,hS⟩ := src
  choose pick hpick using r.chooseAt p h hb hL
  refine ⟨evaluated value pick,fun q hq t ht => (hpick q t hq ht).2,fun hi => hS hi pick ?_⟩
  intro q hq t ht
  have ha : r.Legal (p.v q t) q (q∈p.p.S) (pick q t) := (hpick q t hq ht).1
  obtain ⟨hc,hw,ho⟩ := ha.integral
  exact ⟨ha,hc,hw,ho,ha.basis⟩

end Root

structure ChoiceData (K : Type) [Field K] (B z : ℕ) (U : ℂ) where
  r : Root K B z
  p : PlacesData K B (z^4)
  anchor : K →+* ℂ
  link : anchor r.i=Complex.I ∧ anchor r.U=U

namespace ChoiceData
variable [CharZero K] (s : ChoiceData K B z U)

def system (hz : 0<z) (raw : PairIdx 4 → ℕ → ℕ → ℝ) : AllSystem K B z hz U where
  r := s.r
  anchor := s.anchor
  link := s.link
  p := s.p.p
  v := s.p.v
  atPrime := s.p.normalized
  positive := s.p.positive
  places := s.p.embeddings
  emb := s.p.emb
  weight := s.p.weight
  nonneg := s.p.nonneg
  mass := s.p.mass
  raw := raw

theorem select (h : Input x z B) (hb : ∀ q, m q B≠0 → 7≤m q B)
    (src : ∀ i, (s.r.mark h.hz i).available s.p) :
    ∃ raw, (s.system h.hz raw).localData ∧ (s.system h.hz raw).spectral := by
  choose raw hL hS using fun i => (s.r.mark h.hz i).selectColumns s.p h hb (src i)
  refine ⟨raw,hL,?_⟩
  intro i hi
  have hh := hS i hi
  have ho : Tail.sumAll s.p.p ((s.r.mark h.hz i).row s.p)=
      total s.p.p ((s.r.mark h.hz i).row s.p) :=
    sum_of_support (fun _ hq ho t ht => (s.system h.hz raw).out_row h i hq ho t ht)
  rw [Root.whole,ho] at hh
  exact hh

end ChoiceData

def ChoiceSource : Prop := ∀ (x z y n : ℕ), 7≤n → ∀ h : Input x z (y^n),
  Sums.all8 (y^n) (z^4) → ∀ U, Fiber8 U (y^n) (z^4) →
  ∃ (L : Subfield ℂ) (s : ChoiceData L (y^n) z U), ∀ i, (s.r.mark h.hz i).available s.p

theorem chooseAll (src : ChoiceSource) : AllSource := by
  intro x z y n hn h hall U hu
  obtain ⟨L,s,hc⟩ := src x z y n hn h hall U hu
  obtain ⟨raw,hl,hs⟩ := s.select h (fun _ => seven hn) hc
  exact ⟨L,s.system h.hz raw,hl,hs⟩

theorem ofChoice (src : ChoiceSource) : Source := ofAll (chooseAll src)
theorem readChoice (src : ChoiceSource) : Sums.Source8 := readAll (chooseAll src)

end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.selectColumns
#print axioms FC.Fibre.Octic.ChoiceData.select
#print axioms FC.Fibre.Octic.ofChoice
#print axioms FC.Fibre.Octic.readChoice
