import GaussianBridgeJets
import GaussianBridgeJetFlag

/-! All small-prime and rational-flag coordinate bounds now enter
as arguments to the local spectral tests. The remaining geometric
premise is displayed by ActiveSource, Packet and ActiveQuery. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Gauss
open Sums Mark Refined Gain

variable {K : Type} [Field K] {x y z q : ℕ} {v : Val K} {g : ℝ}

def ActiveQuery (f : Frame K x z) (v : Val K) (q : ℕ) (g : ℝ) : Prop :=
  if q=2 ∨ q=3 then JetQuery f v q g
  else
    ((ord v (B x z f.ι)=0 ∧ ord v (C x z f.ι)=0) → Chart f v 0 →
      Zero.Valid d5 q 0 0 g) ∧
    ∀ m : ℝ, 5≤m → 3*m/10 ≤ m/2-1 →
      (ord v (B x z f.ι)=m → Touch f v 1 (m/2) →
        ShortChart f v (m/2) (3*m/10) → shortPay m≤g) ∧
      (ord v (C x z f.ι)=m → Touch f v (-1) (m/2) →
        LongChart f v (m/2) (3*m/10) → longPay m≤g)

theorem activeQuery [CharZero K] (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (hq : Nat.Prime q)
    (h : ActiveQuery f v q g) : JetQuery f v q g := by
  by_cases h₀ : q=2 ∨ q=3
  · simpa only [ActiveQuery,ite_eq_left h₀] using h
  obtain ⟨h2,h3⟩ := not_or.mp h₀
  rw [ActiveQuery,ite_eq_right h₀] at h
  rw [JetQuery,ite_eq_right h2,ite_eq_right h3]
  refine ⟨h.1,?_⟩
  intro m hm hd
  obtain ⟨hs,hl⟩ := h.2 m hm hd
  exact ⟨fun hb ht => hs hb ht (Jets.short_chart hp he f hv hq h2 h3 hb hm hd ht),
    fun hc ht => hl hc ht (Jets.long_chart hp he f hv hq h2 h3 hc hm hd ht)⟩

def ActiveSource : Prop := ∀ x y z : ℕ, Primitive (x^2) (y^5) (z^6) → x^2+z^6=y^5 →
  (¬2∣y^5) → (¬3∣y^5) → ∀ P : Point x z, ¬RationalPoint P.ζ (P.l/P.m) →
  ∃ L : Subfield ℂ, Nonempty (Packet L x y z P ActiveQuery)

theorem ofActive (src : ActiveSource) : JetSource := by
  intro x y z hp he h2 h3 P hn
  obtain ⟨L,⟨r⟩⟩ := src x y z hp he h2 h3 P hn
  exact ⟨L,⟨r.convert (T:=JetQuery) (fun f => activeQuery hp he f)⟩⟩

theorem activeSource (src : ActiveSource) : Source := ofJets (ofActive src)
theorem readActive (src : ActiveSource) : SourceG := readJets (ofActive src)

end FC.Fibre.Gauss
#check FC.Fibre.Gauss.activeSource
#print axioms FC.Fibre.Gauss.activeSource
#print axioms FC.Fibre.Gauss.readActive
