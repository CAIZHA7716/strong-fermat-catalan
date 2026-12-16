import OpenAIBeal
import OpenAIDenseFinal
import SmallLiterature
import Dual24Conclusion
import Reducible13Terminal

/- Conditional reduction with no Mordell, unit, 15 or 25 hypotheses.
   The general statement needs only the seven restricted small rows
   and a common trace implication besides the geometric input. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace FC
open Fibre Multiplicity FCBridge.Dense Thirteen.Dual

namespace UniformReduction

variable {a b c n : ℕ}

theorem mixed_fifth {d : ℕ} (g : ATG.Geometric) (hd : Refined.Orders 3 d)
    (hp : Primitive (a^2) (b^3) (d^5)) : a=3 ∧ b=2 ∧ d=1 := by
  have hc := (Papers.bases (by decide) (by decide) (by decide) hp).2.2.1
  by_cases hu : d=1
  · subst d
    rw [one_pow] at hp
    exact ⟨(unit_exact hp).1,(unit_exact hp).2,rfl⟩
  exact (full_fifth g (by omega) hd hp).elim

theorem family (g : ATG.Geometric) (hn : 0<n) (hd : 6∣n ∨ (5∣n ∧ 15≤n))
    (hp : Primitive (a^2) (b^3) (c^n)) : a=3 ∧ b=2 ∧ c=1 := by
  have hc := (Papers.bases (by decide) (by decide) hn.ne' hp).2.2.1
  by_cases hu : c=1
  · subst c
    rw [one_pow] at hp
    exact ⟨(unit_exact hp).1,(unit_exact hp).2,rfl⟩
  exfalso
  have hh : 2≤c := by omega
  rcases hd with h|⟨⟨k,hk⟩,h⟩
  · exact nonunit_of_multiple hn h (fun ht he => by have := (six_exact he).2.2;omega) hh hp
  · rw [hk,Nat.mul_comm 5 k] at hp
    exact by_five g (by omega : 3≤k) hh hp

theorem small_row (g : ATG.Geometric) (s : Restricted) (hn : small n) : Covers 2 3 n := by
  have h6 : 6≤n := by unfold small at hn;omega
  apply unit_cases (by omega)
  intro a b c hc hp
  refine Papers.check_sound (checked hn) (s.cubic n a b c hn hp hc (all_cubic g.read h6 hp) ?_)
  rintro rfl
  exact ⟨tenth_thin g hc hp,tenth_large hc hp⟩

theorem pure (g : ATG.Geometric) (hn : 0<n) (hd : 6∣n ∨ (5∣n ∧ 15≤n)) : Covers 2 3 n := by
  intro a b c hp
  obtain ⟨rfl,rfl,rfl⟩ := family g hn hd hp
  simp only [one_pow] at hp ⊢
  exact Mordell.unit _ _ hp

theorem thirteen (g : ATG.Geometric) (tr : BoxCounts13) : Covers 2 3 13 := by
  apply unit_cases (by decide)
  intro a b c hc hp
  obtain ⟨y,z,hs,hy,hz⟩ := Papers.odd_sign (by decide) hp
  have hh := signed_box g hs
  exact (terminal_counts tr hs (by omega) hh.1 hh.2).elim

/-- One trace family, including p=13. This route omits the reducible
    character computation and needs no small-index classification. -/
theorem prime_exact (g : ATG.Geometric) (fr : Papers.AllTraces)
    (hn : 13≤n) (pr : n.Prime) (hp : Primitive (a^2) (b^3) (c^n)) :
    a=3 ∧ b=2 ∧ c=1 := by
  have hc := (Papers.bases (by decide) (by decide) (by omega) hp).2.2.1
  by_cases hu : c=1
  · subst c
    rw [one_pow] at hp
    exact ⟨(unit_exact hp).1,(unit_exact hp).2,rfl⟩
  exfalso
  by_cases h17 : 17≤n
  · exact g.read.prime fr.larger.read h17 pr (by omega) hp
  have hn' : n=13 := by
    rcases small_prime (by omega : 7≤n) (by omega) ((FC.prime_iff n).mpr pr)
      with h|h|h <;> omega
  subst n
  obtain ⟨y,z,hs,hy,hz⟩ := Papers.odd_sign (by decide) hp
  exact nonunit_of_traces g fr.thirteen _ _ _ hs (by omega)

theorem primes (g : ATG.Geometric) (fr : Papers.AllTraces)
    (hn : 13≤n) (pr : n.Prime) : Covers 2 3 n := by
  intro a b c hp
  obtain ⟨rfl,rfl,rfl⟩ := prime_exact g fr hn pr hp
  simp only [one_pow] at hp ⊢
  exact Mordell.unit _ _ hp

/-- A single usable criterion on n in the non-small cubic range. -/
theorem criterion (g : ATG.Geometric) (fr : Papers.AllTraces) (hn : 0<n)
    (hd : 6∣n ∨ (5∣n ∧ 15≤n) ∨ ∃ p : ℕ, 13≤p ∧ p.Prime ∧ p∣n)
    (hp : Primitive (a^2) (b^3) (c^n)) : a=3 ∧ b=2 ∧ c=1 := by
  by_cases hf : 6∣n ∨ (5∣n ∧ 15≤n)
  · exact family g hn hf hp
  obtain ⟨p,hp13,hpr,hpn⟩ := (by tauto : ∃ p : ℕ, 13≤p ∧ p.Prime ∧ p∣n)
  have hc := (Papers.bases (by decide) (by decide) hn.ne' hp).2.2.1
  by_cases hu : c=1
  · subst c
    rw [one_pow] at hp
    exact ⟨(unit_exact hp).1,(unit_exact hp).2,rfl⟩
  exact (nonunit_of_multiple hn hpn (fun ht he => by
    have := (prime_exact g fr hp13 hpr he).2.2;omega) (by omega) hp).elim

theorem inputs (g : ATG.Geometric) (s : Restricted) (fr : Papers.FNSCounts)
    (t13 : Covers 2 3 13) : Inputs where
  beal := OpenAIBeal.large_exponents
  four := by
    intro n hn
    rcases hn.eq_or_lt with rfl|hn
    · exact s.four g.read
    exact (g.read.mixed le_rfl (by omega)).covers
  fiveFive := s.five g.read
  fiveSix := g.read.mixed (by decide) le_rfl
  old := by
    intro n hn
    by_cases h : small n
    · exact small_row g s h
    have hn' : n=12 ∨ n=15 := by unfold Old23 at hn;unfold small at h;omega
    rcases hn' with rfl|rfl <;> exact pure g (by decide) (by decide)
  eleven := small_row g s (by unfold small;omega)
  thirteen := t13
  high := fun _ _ hp hq => g.read.both hp hq
  fiveHigh := fun _ hq => g.read.pq le_rfl hq
  twentyFive := pure g (by decide) (by decide)
  largePrime := fun p hn pr => unit_cases (by omega)
    (fun hc hp => (g.read.prime fr.read hn ((FC.prime_iff p).mp pr) hc hp).elim)

end UniformReduction

theorem strong_restricted (g : ATG.Geometric) (s : Restricted)
    (fr : Papers.FNSCounts) (tr : BoxCounts13) : Strong :=
  strong_of_inputs (UniformReduction.inputs g s fr (UniformReduction.thirteen g tr))

theorem strong_signed (g : ATG.Geometric) (s : SignedRows)
    (fr : Papers.FNSCounts) (tr : BoxCounts13) : Strong :=
  strong_restricted g s.restrict fr tr

theorem strong_common (g : ATG.Geometric) (s : Restricted)
    (fr : Papers.AllTraces) : Strong :=
  strong_of_inputs (UniformReduction.inputs g s fr.larger
    (UniformReduction.primes g fr le_rfl (by decide)))

theorem strong_literature (g : ATG.Geometric) (s : SignedRows)
    (fr : Papers.AllTraces) : Strong := strong_common g s.restrict fr

end FC
#check FC.strong_common
#check FC.strong_literature
#print axioms FC.UniformReduction.prime_exact
#print axioms FC.UniformReduction.criterion
#print axioms FC.strong_common
#print axioms FC.strong_literature
#check FC.strong_restricted
#check FC.strong_signed
#print axioms FC.UniformReduction.mixed_fifth
#print axioms FC.UniformReduction.family
#print axioms FC.UniformReduction.thirteen
#print axioms FC.strong_restricted
#print axioms FC.strong_signed
