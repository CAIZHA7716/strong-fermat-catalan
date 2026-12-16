import GaussianBridgeJetContent
import FeeBridgeTail

/-! Transport the all-prime comparison for the single Gaussian mark.
The conjugation data are needed only at the retained primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Gauss
open Sums Mark Gain

structure AllSpectrum (K : Type) [Field K] (x y z : ℕ) (P : Point x z) where
  s : System K x y z
  anchor : K →+* ℂ
  link : anchor s.f.ι=Complex.I ∧ anchor s.f.ζ=P.ζ ∧ anchor s.f.r=P.r ∧
    anchor s.f.l=P.l ∧ anchor s.f.m=P.m
  atOther : ∀ q, Nat.Prime q → q∉s.p.S → ∀ t∈s.p.above q, At (s.v q t) q
  positive : ∀ q, Nat.Prime q → q∉s.p.S → ∀ t∈s.p.above q, 0≤s.p.weight q t
  places : Finset ℕ
  emb : ℕ → (K →+* ℂ)
  weight : ℕ → ℝ
  nonneg : ∀ t ∈ places, 0≤weight t
  mass : ∑ t ∈ places, weight t=1
  raw : ℕ → ℕ → ℝ

variable {K : Type} [Field K] {x y z q : ℕ} {P : Point x z}

namespace AllSpectrum
variable (r : AllSpectrum K x y z P)

def gain := FeeBridge.perUnit d5 r.raw
def row (q t : ℕ) := r.s.f.content (r.s.v q t)
def height := (∑ t∈r.places, r.weight t*infinity r.s.f (r.emb t))-total r.s.p r.row

def readings : Prop := ∀ q, Nat.Prime q → ∀ t∈r.s.p.above q,
  Columns r.s.f (r.s.v q t) q (r.gain q t)

def spectral : Prop :=
  (∀ φ : K →+* ℂ, ¬RationalPoint (φ r.s.f.ζ) (φ r.s.f.U)) →
  FeeBridge.AllPrimes r.s.p d5 r.raw r.height

theorem outside (hp : Primitive (x^2) (y^5) (z^6)) (hq : q.Prime) (ho : q∉r.s.p.S) :
    (¬q∣y^5) ∧ (¬q∣z^6) ∧ q≠2 ∧ q≠3 := by
  refine ⟨?_,?_,fun he => ho (he.symm ▸ r.s.p.two),fun he => ho (he.symm ▸ r.s.p.three)⟩
  · exact fun hy => ho (r.s.p.left (Nat.mem_primeFactors.mpr ⟨hq,hy,hp.2.1.ne'⟩))
  · exact fun hz => ho (r.s.p.right (Nat.mem_primeFactors.mpr ⟨hq,hz,hp.2.2.1.ne'⟩))

variable [CharZero K]

theorem out_row (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (hq : q.Prime) (ho : q∉r.s.p.S) (t : ℕ) (ht : t∈r.s.p.above q) :
    r.row q t=0 := by
  obtain ⟨hy,hz,h₂,h₃⟩ := r.outside hp hq ho
  exact r.s.f.outside hp he (r.atOther q hq ho t ht) hy hz h₂ h₃

theorem tail (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (hs : r.readings) : FeeBridge.Outside r.s.p r.raw := by
  apply FeeBridge.outside_of_local
  intro q hq ho t ht
  refine ⟨r.positive q hq ho t ht,?_⟩
  obtain ⟨hy,_,h₂,h₃⟩ := r.outside hp hq ho
  have hv := r.atOther q hq ho t ht
  have hu := units_BC hp he r.s.f.hi hv hy
  obtain ⟨E,inst,j,hz,_⟩ := hs q hq t ht
  have hc := Jets.good_idle hp he r.s.f hv hq h₂ h₃ hu
  have hh := (hz (.inr (.inr hu))).valid hq le_rfl hc
  have hg : 0≤r.gain q t := by
    apply Zero.no_loss (P:=d5) (p:=q) (by exact_mod_cast hq.two_le)
    simpa only [neg_zero] using hh
  have hl : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hm : 0<(Gain.mass d5:ℝ) := Positive.supported_d5.mass_pos
  change 0≤r.raw q t/((Gain.mass d5:ℝ)*lg q) at hg
  simpa only [zero_mul] using (le_div_iff₀ (mul_pos hm hl)).mp hg

def truncate (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (hs : r.readings) (hr : r.spectral) : Spectrum K x y z P := by
  obtain ⟨hx,hz⟩ := Sums.bases (by decide) hp.1 hp.2.2.1
  refine ⟨r.s,r.anchor,r.link,r.places,r.emb,r.weight,r.nonneg,r.mass,r.raw,r.row,?_,?_,?_⟩
  · exact fun q hq t ht => r.s.f.actual hz (r.s.atPrime q hq t ht)
  · exact FeeBridge.restrict FeeBridge.match_d5 (hr (r.s.f.irrational hx hz)) (r.tail hp he hs)
  · exact fun q hq t ht => hs q (r.s.p.prime q hq) t ht

end AllSpectrum

def AllSource : Prop := ∀ x y z : ℕ, Primitive (x^2) (y^5) (z^6) → x^2+z^6=y^5 →
  (¬2∣y^5) → (¬3∣y^5) → ∀ P : Point x z, ¬RationalPoint P.ζ (P.l/P.m) →
  ∃ (L : Subfield ℂ) (r : AllSpectrum L x y z P), r.readings ∧ r.spectral

theorem allColumns (src : AllSource) : ColumnSource := by
  intro x y z hp he h2 h3 P hn
  obtain ⟨L,r,hs,hr⟩ := src x y z hp he h2 h3 P hn
  exact ⟨L,⟨r.truncate hp he hs hr⟩⟩

theorem ofAll (src : AllSource) : Source := columnSource (allColumns src)
theorem readAll (src : AllSource) : Sums.SourceG := readColumns (allColumns src)

end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.AllSpectrum.out_row
#print axioms FC.Fibre.Gauss.AllSpectrum.tail
#print axioms FC.Fibre.Gauss.ofAll
#print axioms FC.Fibre.Gauss.readAll
