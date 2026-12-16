import GaussianBridgeJetColumns

/-! Gaussian source at the same level as the octic source. The
single unnormalized comparison supplies the gain used in each
pointwise reading. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Gauss
open Sums Mark Refined Gain

structure Spectrum (K : Type) [Field K] (x y z : ℕ) (P : Point x z) where
  s : System K x y z
  anchor : K →+* ℂ
  link : anchor s.f.ι=Complex.I ∧ anchor s.f.ζ=P.ζ ∧ anchor s.f.r=P.r ∧
    anchor s.f.l=P.l ∧ anchor s.f.m=P.m
  places : Finset ℕ
  emb : ℕ → (K →+* ℂ)
  weight : ℕ → ℝ
  nonneg : ∀ t ∈ places, 0≤weight t
  mass : ∑ t ∈ places, weight t=1
  raw : ℕ → ℕ → ℝ
  d : ℕ → ℕ → ℝ
  row : ∀ q∈s.p.S, ∀ t∈s.p.above q, s.f.valrow (s.v q t) = ↑(d q t)
  spectral : FeeBridge.RawAt s.p d5 raw
    ((∑ t∈places, weight t * infinity s.f (emb t))-total s.p d)
  readings : ∀ q∈s.p.S, ∀ t∈s.p.above q,
    Columns s.f (s.v q t) q (FeeBridge.perUnit d5 raw q t)

variable {K : Type} [Field K] {x y z : ℕ} {P : Point x z}

def Spectrum.packet (r : Spectrum K x y z P) : Packet K x y z P ActiveQuery := by
  refine ⟨r.s,r.anchor,r.link,r.places,r.emb,r.weight,r.nonneg,r.mass,
    FeeBridge.perUnit d5 r.raw,r.d,r.row,?_,?_⟩
  · linarith only [FeeBridge.raw_compare FeeBridge.match_d5 r.spectral]
  · exact fun q hq t ht => (r.readings q hq t ht).query (r.s.p.prime q hq)

def ColumnSource : Prop := ∀ x y z : ℕ, Primitive (x^2) (y^5) (z^6) → x^2+z^6=y^5 →
  (¬2∣y^5) → (¬3∣y^5) → ∀ P : Point x z, ¬RationalPoint P.ζ (P.l/P.m) →
  ∃ L : Subfield ℂ, Nonempty (Spectrum L x y z P)

theorem ofColumns (src : ColumnSource) : ActiveSource := by
  intro x y z hp he h2 h3 P hn
  obtain ⟨L,⟨r⟩⟩ := src x y z hp he h2 h3 P hn
  exact ⟨L,⟨r.packet⟩⟩

theorem columnSource (src : ColumnSource) : Source := activeSource (ofColumns src)
theorem readColumns (src : ColumnSource) : SourceG := readActive (ofColumns src)

end FC.Fibre.Gauss
#check FC.Fibre.Gauss.columnSource
#print axioms FC.Fibre.Gauss.columnSource
#print axioms FC.Fibre.Gauss.readColumns
