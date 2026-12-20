import OneGrid
import Mathlib.Data.Int.Sqrt

namespace SFC3.Complete
open SFC3.Lattice Signs

structure Solution (a b d m B : ℤ) : Prop where
  a_pos : 0 < a
  b_ne : b ≠ 0
  bound : |b| < B
  cop : Int.gcd b (d*m^2) = 1
  eq : a^2+b^3 = d*m^2

/-- The final filter, with the absolute-value assertion included in the guard. -/
def recover (G : Cubic ℤ) (T : BasisMap ℤ) (d m B x y : ℤ) : Option (ℤ × ℤ × ℤ) :=
  let z := T.fst x y
  let w := T.snd x y
  let b := -G.H z w
  let N := d*m^2
  let t := N-b^3
  let a := Int.sqrt t
  if |G.eval z w| = m ∧ Int.gcd z w = 1 ∧ 0 < |b| ∧ |b| < B ∧ Int.gcd b N = 1 ∧
    0 < t ∧ a*a = t then some (a,b,N) else none

variable {G : Cubic ℤ} {T : BasisMap ℤ} {d m g K B Y a b x y z w : ℤ}
  {l : List (Segment (poly G T m))} {ι : Type*} [Fintype ι] {R : ι → Row}

theorem Output.eval_abs (h : Output l x y) (hm : 0 < m) (hv : Divides m (G.change T)) :
    |G.eval (T.fst x y) (T.snd x y)| = m := by
  have he : |value (poly G T m) x y| = 1 := by
    rcases h with ⟨rfl,rfl,ha⟩|⟨_,hu⟩
    · simpa [value] using ha
    · exact hu
  rw [poly_value hv,abs_mul,abs_of_pos hm,he,mul_one]

theorem recover_of_sign (s : Solution a b d m B) (e : EitherSign T z w x y)
    (hc : Int.gcd z w = 1) (hf : |G.eval z w| = m) (hh : G.H z w = -b) :
    recover G T d m B x y = some (a,b,d*m^2) := by
  obtain ⟨he,hH,hg⟩ := e.transport G
  have ht : d*m^2-b^3 = a*a := by linarith only [s.eq]
  have heq : Int.sqrt (a*a) = a := by
    rw [Int.sqrt_eq,Int.natCast_natAbs,abs_of_pos s.a_pos]
  unfold recover
  dsimp only
  rw [he,hf,hH,hh,neg_neg,hg,hc,ht,heq]
  exact ite_eq_left ⟨rfl,rfl,abs_pos.mpr s.b_ne,s.bound,s.cop,mul_pos s.a_pos s.a_pos,rfl⟩

theorem recover_sound {N : ℤ} (he : recover G T d m B x y = some (a,b,N)) :
    N = d*m^2 ∧ Solution a b d m B ∧ Int.gcd (T.fst x y) (T.snd x y) = 1 ∧
      |G.eval (T.fst x y) (T.snd x y)| = m ∧ G.H (T.fst x y) (T.snd x y) = -b := by
  unfold recover at he
  dsimp only at he
  split at he
  · rename_i h
    obtain ⟨hf,hc,hb,hu,hg,hp,hs⟩ := h
    simp only [Option.some.injEq,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    refine ⟨rfl,⟨?_,abs_pos.mp hb,hu,hg,?_⟩,hc,hf,by rw [neg_neg]⟩
    · have hn := Int.sqrt_nonneg (d*m^2-(-G.H (T.fst x y) (T.snd x y))^3)
      exact lt_of_le_of_ne hn (by intro hz; rw [← hz,zero_mul] at hs; exact hp.ne hs)
    · rw [sq,hs,sub_add_cancel]
  · contradiction

theorem verify_one (h : Checked G T d m g K B Y l) (hr : Good R) (ht : Certificate R T)
    (s : Solution a b d m B) (hz : InL R z w) (hc : Int.gcd z w = 1)
    (hf : |G.eval z w| = m) (hh : G.H z w = -b) :
    ∃ x y, EitherSign T z w x y ∧ Int.gcd x y = 1 ∧ Output l x y ∧
      recover G T d m B x y = some (a,b,d*m^2) := by
  obtain ⟨x,y,e,cp,out⟩ := one_grid h hr ht hz hc hf hh ((neg_le_abs b).trans_lt s.bound)
  exact ⟨x,y,e,cp,out,recover_of_sign s e hc hf hh⟩

end SFC3.Complete
