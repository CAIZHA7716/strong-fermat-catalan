import FrameExistence
import OrdinaryGrid
import Segments
import IntegerCut

namespace SFC3.Complete
open Signs Scaled SFC3.Lattice

/-- Integer checks sufficient for one lattice. The index is read off the basis. -/
structure Checked (G : Cubic ℤ) (T : BasisMap ℤ) (d m g K B Y : ℤ)
    (l : List (Segment (poly G T m))) : Prop where
  ne : d ≠ 0
  delta : G.delta = 4*d
  pos : 0 < m
  index : g*|T.det| = m
  divides : Divides m (G.change T)
  bounds : Bounds G T d |T.det| g K B Y
  chain : Chain K Y 1 l

variable {G : Cubic ℤ} {T : BasisMap ℤ} {d m g K B Y x y b z w : ℤ}
  {l : List (Segment (poly G T m))}

theorem Checked.positive (h : Checked G T d m g K B Y l) {P : BasisMap ℝ}
    (f : Form d G P) (hy : 1 ≤ y) (hc : Int.gcd x y = 1)
    (hf : |G.eval (T.fst x y) (T.snd x y)| = m)
    (hh : G.H (T.fst x y) (T.snd x y) = -b) (hb : -b < B) : Hit l x y := by
  have hi : 0 < g*|T.det| := h.index.symm ▸ h.pos
  have hg : 0 < g := pos_of_mul_pos_left hi (abs_nonneg _)
  have ht : 0 < |T.det| := pos_of_mul_pos_right hi hg.le
  obtain ⟨grid,hk⟩ := f.checked_grid ht rfl hg h.index h.bounds.large h.bounds.rate
    h.bounds.short
  have hu := h.bounds.truncate f grid hy hf hh hb
  obtain ⟨⟨α,hr,ha⟩,_⟩ := f.approx_int grid hy hf hh hk
  have hd : Count.disc (poly G T m) ≠ 0 := by
    have he := poly_disc h.divides h.pos h.index h.delta
    intro hz
    rw [hz,zero_mul] at he
    exact (mul_ne_zero (mul_ne_zero (by decide) h.ne) (pow_ne_zero _ h.pos.ne')) he.symm
  exact h.chain.hit h.bounds.scale hd hy hu hc ⟨α,(poly_root h.divides h.pos α).mp hr,ha⟩

def EitherSign (T : BasisMap ℤ) (z w x y : ℤ) : Prop :=
  (T.fst x y = z ∧ T.snd x y = w) ∨ (T.fst x y = -z ∧ T.snd x y = -w)

theorem orient (rep : Represents T z w (x,y)) (hc : Int.gcd x y = 1) :
    ∃ X Y, EitherSign T z w X Y ∧ Int.gcd X Y = 1 ∧ ((X = 1 ∧ Y = 0) ∨ 1 ≤ Y) := by
  change T.fst x y = z ∧ T.snd x y = w at rep
  have neg : EitherSign T z w (-x) (-y) := by
    right
    rw [← rep.1,← rep.2]
    unfold BasisMap.fst BasisMap.snd
    constructor <;> ring
  have cn : Int.gcd (-x) (-y) = 1 := by simpa using hc
  rcases lt_trichotomy y 0 with hn|rfl|hp
  · exact ⟨-x,-y,neg,cn,Or.inr (by omega)⟩
  · have hx : x.natAbs = 1 := by simpa using hc
    rcases (show x = 1 ∨ x = -1 by omega) with e|e
    · exact ⟨x,0,Or.inl rep,hc,Or.inl ⟨e,rfl⟩⟩
    · exact ⟨-x,-0,neg,cn,Or.inl ⟨by omega,by omega⟩⟩
  · exact ⟨x,y,Or.inl rep,hc,Or.inr (by omega)⟩

theorem EitherSign.transport (h : EitherSign T z w x y) (G : Cubic ℤ) :
    |G.eval (T.fst x y) (T.snd x y)| = |G.eval z w| ∧
      G.H (T.fst x y) (T.snd x y) = G.H z w ∧
      Int.gcd (T.fst x y) (T.snd x y) = Int.gcd z w := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · simp [h₁,h₂]
  · rw [h₁,h₂,show G.eval (-z) (-w) = -G.eval z w by unfold Cubic.eval; ring,abs_neg]
    simp [Cubic.H,quad]

variable {ι : Type*} [Fintype ι] {R : ι → Row}

/-- Completeness for a primitive vector in an arbitrary certified kernel lattice.
    No real parameters, root table, approximation or length assumptions. -/
theorem one_grid (h : Checked G T d m g K B Y l) (hr : Good R) (ht : Certificate R T)
    (hz : InL R z w) (hc : Int.gcd z w = 1)
    (hf : |G.eval z w| = m) (hh : G.H z w = -b) (hb : -b < B) :
    ∃ x y, EitherSign T z w x y ∧ Int.gcd x y = 1 ∧ Output l x y := by
  obtain ⟨P,f⟩ := target_frame h.ne h.delta hc (abs_pos.mp (hf.symm ▸ h.pos))
  obtain ⟨⟨u,v⟩,⟨rep,cp⟩,_⟩ := (ht.primitive_iff hr hc).mp hz
  obtain ⟨x,y,hs,co,hy⟩ := orient rep cp
  obtain ⟨he,hH,_⟩ := hs.transport G
  have hv := poly_unit h.divides h.pos (he.trans hf)
  refine ⟨x,y,hs,co,?_⟩
  rcases hy with ⟨rfl,rfl⟩|hy
  · exact Or.inl ⟨rfl,rfl,by simpa [value] using hv⟩
  · exact Or.inr ⟨h.positive f hy co (he.trans hf) (hH.trans hh) hb,hv⟩

end SFC3.Complete
