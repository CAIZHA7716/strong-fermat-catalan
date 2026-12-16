import GaussianBridgeEstimate

/-! Single-mark Gaussian D-cover. The remaining geometric premise gives
a normalized place system, a comparison in raw homogeneous coordinates
and local pivot data. Its finite term, archimedean term and per-prime
conjugate averages are computed below. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Gauss
open Sums Mark Refined

variable {K : Type} [Field K] {x y z : ℕ}

def infinity (f : Frame K x z) (e : K →+* ℂ) :=
  Real.log (ellipsoid (e f.ζ) (e f.l) (e f.m))/2

theorem infinity_eq (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (P : Point x z) (e : K →+* ℂ) : infinity f e=arch P := by
  have hi := congrArg e f.hi
  have hz := congrArg e f.hz
  have hf := congrArg e f.hf
  have hl := congrArg e f.hl
  have hm := congrArg e f.hm
  simp only [B,C,map_mul,map_pow,map_add,map_sub,map_neg,map_one,map_zero,
    map_natCast] at hi hz hf hl hm
  exact same_arch hp he P hi hz hf hl hm

/-- Each comparison uses a single mark. No mean over conjugate primes,
archimedean cubic, or finite height saving is postulated. -/
structure Raw (K : Type) [Field K] (x y z : ℕ) (P : Point x z) where
  s : System K x y z
  anchor : K →+* ℂ
  link : anchor s.f.ι=Complex.I ∧ anchor s.f.ζ=P.ζ ∧ anchor s.f.r=P.r ∧
    anchor s.f.l=P.l ∧ anchor s.f.m=P.m
  places : Finset ℕ
  emb : ℕ → (K →+* ℂ)
  weight : ℕ → ℝ
  nonneg : ∀ t ∈ places, 0≤weight t
  mass : ∑ t ∈ places, weight t=1
  g : ℕ → ℕ → ℝ
  d : ℕ → ℕ → ℝ
  row : ∀ q∈s.p.S, ∀ t∈s.p.above q, s.f.valrow (s.v q t) = ↑(d q t)
  spectral : total s.p g + total s.p d ≤
    (∑ t∈places, weight t * infinity s.f (emb t)) + Fees.fee Fees.D
  localData : ∀ q∈s.p.S, ∀ t∈s.p.above q, Query s.f (s.v q t) q (g q t)

def Source : Prop := ∀ x y z : ℕ, Primitive (x^2) (y^5) (z^6) → x^2+z^6=y^5 →
  (¬2∣y^5) → (¬3∣y^5) → ∀ P : Point x z, ¬RationalPoint P.ζ (P.l/P.m) →
  ∃ L : Subfield ℂ, Nonempty (Raw L x y z P)

variable [CharZero K] {P : Point x z}
def top (B₀ : ℕ) (P : Point x z) :=
  lg B₀/12 + Real.log 3/4 + Real.log (u P+w P)/2

def family (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (r : Raw K x y z P) : Family (y^5) (z^6) (Fin 1) (top (y^5) P) (Fees.fee Fees.D) where
  toPlaces := r.s.p
  gain := fun _ => r.g
  adjust := fun _ => r.s.save
  height := fun _ => arch P-total r.s.p r.d
  compare := by
    intro _
    have hs := r.spectral
    simp_rw [infinity_eq hp he r.s.f P] at hs
    rw [← Finset.sum_mul,r.mass,one_mul] at hs
    linarith only [hs]
  heights := by
    have h := save_bound hp he r.s (d:=r.d) (fun q hq t ht => (r.row q hq t ht).le)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul,Nat.cast_one,
      one_mul,arch_eq hp he,top]
    linarith only [h]

theorem estimate (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (r : Raw K x y z P) :
    Nonempty (Estimate (y^5) (z^6) lowerG (amountG (y^5) (u P) (w P))) := by
  let f := family hp he r
  refine ⟨⟨f.S,f.left,f.right,f.two,f.three,mean f,global f,?_⟩⟩
  intro q hq
  have h := prime_gain hp he r.s hq r.g (r.localData q hq)
  unfold mean
  rw [Fin.sum_univ_one,Fintype.card_fin,Nat.cast_one,div_one]
  exact h

theorem read (src : Source) : SourceG := by
  intro x y z hp he h2 h3 hn
  obtain ⟨P⟩ := point_exists hp he
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have hnr := hn P.ζ (P.l/P.m) P.r P.hz P.hf (mark hz P)
  obtain ⟨L,⟨r⟩⟩ := src x y z hp he h2 h3 P hnr
  obtain ⟨hu,hw,hc⟩ := cubes hp he P
  exact ⟨u P,w P,hu,hw,hc,estimate hp he r⟩

end FC.Fibre.Gauss
#check FC.Fibre.Gauss.read
#print axioms FC.Fibre.Gauss.infinity_eq
#print axioms FC.Fibre.Gauss.estimate
#print axioms FC.Fibre.Gauss.read
