import HeightSum12Unit
import PrimeOrder

/-! The full set of primes in the twelve-point comparison. The
hypothesis on A includes a square and either possible coefficient
of the square after the fourth-power splitting. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.Infinity12
open Jet Mark
variable {K : Type} [Field K] [CharZero K] {z w : K}
    {A B C : ℕ} {j : ℚ} {X : PairIdx 6 → K} {U : ℂ}
    {p : Places B C} {v : ℕ → ℕ → Val K}

def NoOddSimple (A : ℕ) := ∀ q : ℕ, q≠2 → A.factorization q≠1

theorem NoOddSimple.square (a : ℕ) : NoOddSimple (a^2) := by
  intro q _
  rw [fac_pow]
  omega

theorem NoOddSimple.quartic (a : ℕ) {g : ℕ} (hg : g=1 ∨ g=2) :
    NoOddSimple ((3-g)*a^2) := by
  intro q hq
  by_cases ha : a=0
  · simp [ha]
  have hc : 3-g=1 ∨ 3-g=2 := by omega
  rw [Nat.factorization_mul (show 3-g≠0 by omega) (pow_ne_zero 2 ha),Finsupp.add_apply,
    fac_small hc,ite_eq_right (fun h => hq h.2),zero_add]
  exact square _ _ hq

theorem irrational (pair : Eisen z w) (o : Orbit j X)
    (hall : ∀ ζ V : ℂ, standard ζ → fiber12 V j → ¬RationalPoint ζ V)
    (i : PairIdx 6) : Tail.Irrational z (X i) :=
  fun φ => hall _ _ (Infinity24.eisen_image pair φ).1 (o.image φ i)

theorem filled (hp : Primitive A B C) (hA : NoOddSimple A) (hr : Ratio12 A B C j)
    (o : Orbit j X)
    (nv : ∀ q : ℕ, q.Prime → ∀ i∈p.above q, Normal (v q i) q) (i : PairIdx 6) :
    Tail.Filled p v (X i) := by
  intro q hq hs l hl
  obtain ⟨h₂,h₃,hB,hC⟩ := Tail.away p hp.2.1 hp.2.2.1 hq hs
  have hv := nv q hq l hl
  have s : Scale (v q l) 0 0 := by simpa [At,h₂,h₃] using normal_at hv
  have hj := j_order hv hp.2.1 hp.2.2.1 hr.1
  rw [hB,hC,Nat.cast_zero,sub_zero] at hj
  refine ⟨s,(unit_data s (o.eqn i) hj).1.ge,?_⟩
  intro E _ J
  simpa only [ite_eq_right h₃,neg_zero] using
    (odd_data J hv hq h₂ hp (hA q h₂) hB hC hr (o.eqn i)).2

section
variable {P : Gain.Profile} {L : List Fees.Interval}
    (m : FeeBridge.Match P L) (support : Positive.Supported P)
    (hp : Primitive A B C) (hA : NoOddSimple A) (hr : Ratio12 A B C j)
    (pair : Eisen z w) (o : Orbit j X)
    (hall : ∀ ζ V : ℂ, standard ζ → fiber12 V j → ¬RationalPoint ζ V)
    (nv : ∀ q : ℕ, q.Prime → ∀ i∈p.above q, Normal (v q i) q)
    (pos : ∀ q : ℕ, q.Prime → ∀ i∈p.above q, 0≤p.weight q i)
    (inf : PairIdx 6 → ℝ) (raw : PairIdx 6 → ℕ → ℕ → ℝ)
    (loc : ∀ i, Tail.Local p v z w (X i) P (raw i))

include m support hp hA hr pair o hall nv pos loc in
theorem all_raw (sp : ∀ i, Tail.Irrational z (X i) →
    FeeBridge.AllPrimes p P (raw i) (inf i-Tail.sumAll p (row v z w X i))) :
    ∀ i, FeeBridge.RawAt p P (raw i) (inf i-total p (row v z w X i)) :=
  fun i => Tail.truncate m pair support pos (filled hp hA hr o nv i)
    (loc i) (sp i (irrational pair o hall i))

include m support hp hA hr pair o hall nv pos loc in
theorem restricted_raw (sp : ∀ i, Tail.Irrational z (X i) →
    FeeBridge.AllPrimes p P (raw i) (inf i-total p (row v z w X i))) :
    ∀ i, FeeBridge.RawAt p P (raw i) (inf i-total p (row v z w X i)) := by
  apply all_raw m support hp hA hr pair o hall nv pos inf raw loc
  intro i hi
  have h : Tail.sumAll p (row v z w X i) = total p (row v z w X i) :=
    Tail.sum_eq pair (filled hp hA hr o nv i)
  rw [h]
  exact sp i hi
end
end FC.Fibre.Infinity12
#print axioms FC.Fibre.Infinity12.NoOddSimple.quartic
#print axioms FC.Fibre.Infinity12.irrational
#print axioms FC.Fibre.Infinity12.filled
#print axioms FC.Fibre.Infinity12.all_raw
#print axioms FC.Fibre.Infinity12.restricted_raw
