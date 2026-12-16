import ATGMarkExtension
import ATGMarkTransfer

/-! The weighted volume and the global discriminant correction, computed as a sum over actual finite places. The finite layer count and its valuation use a single discriminant D. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Spectral Local FeeBridge

variable {K : Type} [Field K] [NumberField K] {X Y : K}
    {N n : ℕ} {P : Gain.Profile}

def delta (e D : ℕ) (v : Site K) :=
  mass v*((D.factorization (rational v):ℝ)*lg (rational v))/e

theorem delta_sum (K : Type) [Field K] [NumberField K] (e D : ℕ) :
    HasSum (delta (K:=K) e D) (lg D/e) := by
  let f (v : Site K) := mass v*((D.factorization (rational v):ℝ)*lg (rational v))
  have hf : Function.HasFiniteSupport f := by
    apply H.finite _ D.primeFactors
    intro v hv
    have h : D.factorization (rational v)=0 := Finsupp.notMem_support_iff.mp hv
    simp only [f,h,Nat.cast_zero,zero_mul,mul_zero]
  have h : Summable f := summable_of_hasFiniteSupport hf
  have hh := collect_sum h
  have he : collect f=fun q : ℕ => (D.factorization q:ℝ)*lg q := by
    funext q
    by_cases hq : q.Prime
    · rw [collect,dite_eq_left hq]
      change (∑ z : Finite.Over K ⟨q,hq⟩, Finite.mass K ⟨q,hq⟩ z*
        ((D.factorization q:ℝ)*lg q)) = _
      rw [←Finset.sum_mul]
      exact (congrArg (fun t : ℝ => t*((D.factorization q:ℝ)*lg q))
        (Finite.sum_mass K ⟨q,hq⟩)).trans (one_mul _)
    rw [collect,dite_eq_right hq,Nat.factorization_eq_zero_of_not_prime _ hq,Nat.cast_zero,zero_mul]
  rw [he] at hh
  have he' : (∑' v,f v)=lg D := by
    rw [←hh.tsum_eq,tsum_eq_sum (s:=D.primeFactors),log_factor_sum (Finset.Subset.refl _)]
    intro q hq
    have h : D.factorization q=0 := Finsupp.notMem_support_iff.mp hq
    simp [h]
  rw [←he']
  exact h.hasSum.div_const _

abbrev Mix (v : Site K) (e D : ℕ) :=
  Joint.Change (siteRing v).A (Period.Inverted (siteRing v).A (rational v)) (siteRing v).v
    e ((D.factorization (rational v):ℝ)/2)

variable (G : Grid P N) {D : ℕ}
def contribution (d : Data X Y) (v : Site K) (b : Mix v G.e D) (n : ℕ) :=
  mass v*(siteSymbol d v).jointAverage ((siteRing v).normalized v.1.prop) v.1.prop
    (siteRing v).bij (siteRoot v) b N n P (d.w v)

theorem contribution_eq (d : Data X Y) (v : Site K) (b : Mix v G.e D)
    (hs : Positive.Supported P) (hN : 4≤N) (hn : Even n) :
    contribution G d v b n=
    G.e*(Sym.J n*(mass v*d.localGain (Cp.atlas K) P v + adjust X Y v*R (rev P))+
      Sym.rank n*n^2*traceContact N v) + delta G.e D v/2*G.symSquare n := by
  have hy : Ge (Finite.val K (rational v) (label v)) (d.y v) 0 := by
    rw [label_val];exact d.unit v
  have hh := Symbol.jointDensity_eval
    (fun u => (siteSymbol d v).display ((siteRing v).normalized v.1.prop) u (siteRing v).bij)
    v.1.prop (siteRing v).bij (siteRoot v) G b (siteVal d v) hs (d.nonneg v) hN hn
    (r:=((siteRing v).model v.1.prop).chart (d.y v) hy)
    ((siteRing v).expansion v.1.prop hy)
    ((Cp.actual K (rational v) v.1.prop (label v) (label_mem v) _ hy).represents hy)
  dsimp only [contribution,Symbol.jointAverage]
  rw [hh.2,←site_weighted d v hs hN hn,
    siteVolume_eq d v hs hN hn,delta]
  ring

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.delta_sum
#print axioms FC.Fibre.ATG.H.Power.contribution_eq
