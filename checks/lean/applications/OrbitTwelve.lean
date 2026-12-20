import MordellTail
import TwelveAssembly
import TwelveCosts

/-!
Use the signed classification on an arithmetic progression of multiples.
The sequence and the local orders come as data. No construction of the
local elliptic groups in Lean is implicit here.
-/
set_option autoImplicit false
namespace SFC12
open SFC3.Route

/-- Numerators and denominators of the positive multiples of a point,
with a local index for the kernel to depth two at each prime. -/
structure Orbit (D : ℤ) where
  X : ℕ → ℤ
  Y : ℕ → ℤ
  Z : ℕ → ℕ
  index : ℕ → ℕ
  nonzero : D ≠ 0
  Xne : ∀ n, 0 < n → X n ≠ 0
  Yne : ∀ n, 0 < n → Y n ≠ 0
  Zpos : ∀ n, 0 < n → 0 < Z n
  cop : ∀ n, 0 < n → (X n).natAbs.Coprime (Z n)
  curve : ∀ n, 0 < n → Y n ^ 2 = X n ^ 3 + D * (Z n:ℤ)^6
  ipos : ∀ p, Nat.Prime p → 0 < index p
  deep : ∀ p, Nat.Prime p → ∀ n, 0 < n → index p ∣ n → p^2 ∣ Z n

namespace Orbit
variable {D : ℤ} (o : Orbit D)

/-- One index forces all primes up to a given bound to depth two. -/
def multiple (B : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (B+1)).filter Nat.Prime, o.index p

theorem positive (B : ℕ) : 0 < o.multiple B :=
  Finset.prod_pos (fun _ hp => o.ipos _ (Finset.mem_filter.mp hp).2)

theorem all_deep {B n p : ℕ} (hn : 0 < n) (ht : o.multiple B ∣ n)
    (hp : Nat.Prime p) (hle : p ≤ B) : p^2 ∣ o.Z n := by
  refine o.deep p hp n hn (dvd_trans ?_ ht)
  exact Finset.dvd_prod_of_mem o.index
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)

/-- Every positive multiple in the progression has a simple prime
outside the prescribed initial segment. -/
theorem progression (tail : Tail) (b : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ n, 0 < n → M ∣ n →
      ∃ p : ℕ, p.Prime ∧ b < p ∧ p ∣ o.Z n ∧ ¬p^2 ∣ o.Z n := by
  let B := max 2 (max b D.natAbs)
  refine ⟨o.multiple B,o.positive B,?_⟩
  intro n hn ht
  have h2 := o.all_deep hn ht Nat.prime_two (le_max_left _ _)
  have h2' := Nat.le_of_dvd (o.Zpos n hn) h2
  have hs : Supported D (o.Z n) := by
    intro p hp hd
    have hpd := Nat.le_of_dvd (Int.natAbs_pos.mpr o.nonzero) hd
    have hB : p ≤ B := hpd.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (o.all_deep hn ht hp hB)
  obtain ⟨p,hp,hz,hz2⟩ := prime_exactly_once tail o.nonzero (o.Xne n hn) (o.Yne n hn)
    (by omega : 1 < o.Z n) (o.cop n hn) (o.curve n hn) hs
  have hg : B < p := lt_of_not_ge (fun he => hz2 (o.all_deep hn ht hp he))
  exact ⟨p,hp,lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hg,hz,hz2⟩

/-- At good primes N is the group size and r is the order of the point.
The reduction kernel modulo p² is killed by p, so the lifted order is
either r or pr. The trivial point count suffices. -/
def Local (N : ℕ → ℕ) : Prop :=
  ∀ p, Nat.Prime p → 5 ≤ p → ¬ p ∣ D.natAbs →
    N p ≤ 2*p+1 ∧ ∃ r : ℕ, 0 < r ∧ r ∣ N p ∧
      (o.index p = r ∨ o.index p = p*r) ∧
      (∀ n, 0 < n → (p ∣ o.Z n ↔ r ∣ n)) ∧
      (∀ n, 0 < n → p^2 ∣ o.Z n → o.index p ∣ n) ∧ 0 < N p

def NonWieferich (N : ℕ → ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ ¬p ∣ D.natAbs ∧ p ∣ o.Z (N p) ∧ ¬p^2 ∣ o.Z (N p)

theorem unbounded (tail : Tail) {N : ℕ → ℕ} (loc : o.Local N) (b : ℕ) :
    ∃ p, b < p ∧ o.NonWieferich N p := by
  let B := max (max 5 b) (max D.natAbs (o.Z 2))
  obtain ⟨m,hm,prog⟩ := o.progression tail B
  obtain ⟨p,hp,hg,hz,hs⟩ := prog m hm (dvd_refl m)
  unfold B at hg
  have h5 : 5 ≤ p := by omega
  have hd : ¬p ∣ D.natAbs :=
    fun e => (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr o.nonzero) e)) (by omega)
  obtain ⟨hc,r,hr,hN,alt,rank,lift,hn⟩ := loc p hp h5 hd
  refine ⟨p,by omega,hp,h5,hd,(rank (N p) hn).mpr hN,?_⟩
  intro h2
  rcases alt with h|h
  · exact hs (o.deep p hp m hm (h.symm ▸ (rank m hm).mp hz))
  · have nr : ¬r ∣ 2 := by
      intro e
      have := Nat.le_of_dvd (o.Zpos 2 (by decide)) ((rank 2 (by decide)).mpr e)
      omega
    have big : 3 ≤ r := by
      by_contra h'
      have : r = 1 ∨ r = 2 := by omega
      rcases this with h₁|h₂
      · exact nr (h₁.symm ▸ one_dvd _)
      · exact nr (h₂.symm ▸ dvd_refl _)
    have hle := Nat.le_of_dvd hn (lift _ hn h2)
    rw [h] at hle
    have := Nat.mul_le_mul_left p big
    omega

theorem unbounded_of_costs (cost : Costs12) (pack : Packets12)
    {N : ℕ → ℕ} (loc : o.Local N) (b : ℕ) :
    ∃ p, b < p ∧ o.NonWieferich N p :=
  o.unbounded (tail_of_costs cost pack) loc b

end Orbit
end SFC12
#print SFC12.Orbit.Local
#check SFC12.Orbit.progression
#check SFC12.Orbit.unbounded
#print axioms SFC12.Orbit.progression
#print axioms SFC12.Orbit.unbounded
#print axioms SFC12.Orbit.unbounded_of_costs
