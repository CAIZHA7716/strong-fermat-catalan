import GaussianBridgeJetMenus

/-! Choose one column per place for the actual Gaussian mark. The
involution over the retained primes is used only in the final order
comparison, after the single-column choice has been made. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Gauss
open Jet Gain Spectral Mark

structure ChoiceData (K : Type) [Field K] (x y z : ℕ) (P : Point x z) where
  p : PlacesData K (y^5) (z^6)
  f : Frame K x z
  anchor : K →+* ℂ
  link : anchor f.ι=Complex.I ∧ anchor f.ζ=P.ζ ∧ anchor f.r=P.r ∧
    anchor f.l=P.l ∧ anchor f.m=P.m
  σ : ℕ → ℕ → ℕ
  closed : ∀ q∈p.p.S, ∀ t∈p.p.above q, σ q t ∈ p.p.above q
  involutive : ∀ q∈p.p.S, ∀ t∈p.p.above q, σ q (σ q t)=t
  sameWeight : ∀ q∈p.p.S, ∀ t∈p.p.above q, p.p.weight q (σ q t)=p.p.weight q t
  conjugation : ∀ q∈p.p.S, ∀ t∈p.p.above q, ∀ a b : ℕ,
    p.v q (σ q t) ((a:K)+f.ι*b) = p.v q t ((a:K)-f.ι*b)

namespace ChoiceData
variable {K : Type} [Field K] {x y z : ℕ} {P : Point x z}
  (s : ChoiceData K x y z P)

def rows : EisenRows K Unit := ⟨s.f.ζ,fun _ => s.f.l,fun _ => s.f.m,s.f.hz⟩

def system : System K x y z where
  p := s.p.p
  f := s.f
  v := s.p.v
  atPrime q hq := s.p.normalized q (s.p.p.prime q hq)
  σ := s.σ
  closed := s.closed
  involutive := s.involutive
  sameWeight := s.sameWeight
  conjugation := s.conjugation

def spectrum (raw : ℕ → ℕ → ℝ) : AllSpectrum K x y z P where
  s := s.system
  anchor := s.anchor
  link := s.link
  atOther q hq _ := s.p.normalized q hq
  positive q hq _ := s.p.positive q hq
  places := s.p.embeddings
  emb := s.p.emb
  weight := s.p.weight
  nonneg := s.p.nonneg
  mass := s.p.mass
  raw := raw

theorem select [CharZero K] (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (src : s.rows.source s.p d5 (menu y) (fun _ => False)) :
    ∃ raw, (s.spectrum raw).readings ∧ (s.spectrum raw).spectral := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  obtain ⟨raw,hL,hS⟩ := s.rows.picks s.p d5 (menu y) (fun _ => False)
    (fun _ => s.f.m_ne hz) Positive.supported_d5 (finite_menu y) src
  refine ⟨raw (),?_,?_⟩
  · intro q hq t ht
    obtain ⟨E,inst,j,hj⟩ := hL q hq t ht
    exact s.f.from_columns hp he s.p hq (s.p.normalized q hq t ht) (hj ()).1
  · intro hi
    have hh := hS () hi
    have heq : Tail.sumAll s.p.p (s.rows.row s.p ())=total s.p.p (s.rows.row s.p ()) :=
      sum_of_support (fun _ hq ho t ht => (s.spectrum (raw ())).out_row hp he hq ho t ht)
    rw [EisenRows.whole,heq] at hh
    exact hh

end ChoiceData

def ChoiceSource : Prop := ∀ x y z : ℕ, Primitive (x^2) (y^5) (z^6) → x^2+z^6=y^5 →
  (¬2∣y^5) → (¬3∣y^5) → ∀ P : Point x z, ¬RationalPoint P.ζ (P.l/P.m) →
  ∃ (L : Subfield ℂ) (s : ChoiceData L x y z P), s.rows.source s.p d5 (menu y) (fun _ => False)

theorem chooseAll (src : ChoiceSource) : AllSource := by
  intro x y z hp he h₂ h₃ P hn
  obtain ⟨L,s,h⟩ := src x y z hp he h₂ h₃ P hn
  obtain ⟨raw,hl,hs⟩ := s.select hp he h
  exact ⟨L,s.spectrum raw,hl,hs⟩

theorem ofChoice (src : ChoiceSource) : Source := ofAll (chooseAll src)
theorem readChoice (src : ChoiceSource) : Sums.SourceG := readAll (chooseAll src)

end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.ChoiceData.select
#print axioms FC.Fibre.Gauss.ofChoice
#print axioms FC.Fibre.Gauss.readChoice
