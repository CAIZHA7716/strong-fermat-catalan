import GaussianBridge
import GaussianBridgeJetThree

/-! A version of the Gaussian comparison in which every zero-weight
test takes a normalized-coordinate certificate as an explicit input. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Gauss
open Sums Mark Refined Gain

variable {K : Type} [Field K] {x y z q : ℕ} {v : Val K} {g : ℝ}

def JetQuery (f : Frame K x z) (v : Val K) (q : ℕ) (g : ℝ) : Prop :=
  if q=2 then
    let a := ord v (1+f.r)
    let b := ord v (1-f.r)
    ((a=1/2 ∧ b=1/2) → Chart f v 1 → Zero.Valid d5 2 0 (-1) g) ∧
    (((a=1 ∧ 3≤b) ∨ (b=1 ∧ 3≤a)) → Chart f v (1/3) → Zero.Valid d5 2 0 (-(1/3)) g)
  else if q=3 then
    (ord v (B x z f.ι)=0 ∧ ord v (C x z f.ι)=0) → Chart f v (1/2) →
      Zero.Valid d5 3 0 (-(1/2)) g
  else
    ((ord v (B x z f.ι)=0 ∧ ord v (C x z f.ι)=0) → Chart f v 0 →
      Zero.Valid d5 q 0 0 g) ∧
    ∀ m : ℝ, 5≤m → 3*m/10 ≤ m/2-1 →
      (ord v (B x z f.ι)=m → Touch f v 1 (m/2) → shortPay m≤g) ∧
      (ord v (C x z f.ι)=m → Touch f v (-1) (m/2) → longPay m≤g)

theorem jetQuery [CharZero K] (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (hq : Nat.Prime q)
    (h : JetQuery f v q g) : Query f v q g := by
  by_cases h2 : q=2
  · subst q
    simp only [JetQuery,Query,ite_true] at h ⊢
    exact ⟨fun a => h.1 a (Jets.two_half hp he f hv a),fun a => h.2 a (Jets.two_deep hp he f hv a)⟩
  by_cases h3 : q=3
  · subst q
    simp only [JetQuery,Query,h2,ite_true,ite_false] at h ⊢
    exact fun a => h a (Jets.three hp he f hv)
  simp only [JetQuery,Query,h2,h3,ite_false] at h ⊢
  exact ⟨fun a => h.1 a (Jets.good_idle hp he f hv hq h2 h3 a),h.2⟩

structure Packet (K : Type) [Field K] (x y z : ℕ) (P : Point x z)
    (R : Frame K x z → Val K → ℕ → ℝ → Prop) where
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
  localData : ∀ q∈s.p.S, ∀ t∈s.p.above q, R s.f (s.v q t) q (g q t)

variable {P : Point x z} {R T : Frame K x z → Val K → ℕ → ℝ → Prop}

def Packet.convert (r : Packet K x y z P R)
    (h : ∀ (f : Frame K x z) {v : Val K} {q : ℕ} {g : ℝ},
    At v q → Nat.Prime q → R f v q g → T f v q g) : Packet K x y z P T :=
  ⟨r.s,r.anchor,r.link,r.places,r.emb,r.weight,r.nonneg,r.mass,r.g,r.d,r.row,r.spectral,
    fun q hq t ht => h r.s.f (r.s.atPrime q hq t ht) (r.s.p.prime q hq) (r.localData q hq t ht)⟩

def Packet.raw (r : Packet K x y z P Query) : Raw K x y z P :=
  ⟨r.s,r.anchor,r.link,r.places,r.emb,r.weight,r.nonneg,r.mass,r.g,r.d,r.row,r.spectral,r.localData⟩

def JetSource : Prop := ∀ x y z : ℕ, Primitive (x^2) (y^5) (z^6) → x^2+z^6=y^5 →
  (¬2∣y^5) → (¬3∣y^5) → ∀ P : Point x z, ¬RationalPoint P.ζ (P.l/P.m) →
  ∃ L : Subfield ℂ, Nonempty (Packet L x y z P JetQuery)

theorem ofJets (src : JetSource) : Source := by
  intro x y z hp he h2 h3 P hn
  obtain ⟨L,⟨r⟩⟩ := src x y z hp he h2 h3 P hn
  exact ⟨L,⟨(r.convert (T:=Query) (fun f => jetQuery hp he f)).raw⟩⟩

theorem readJets (src : JetSource) : SourceG := read (ofJets src)

end FC.Fibre.Gauss
#check FC.Fibre.Gauss.ofJets
#print axioms FC.Fibre.Gauss.readJets
