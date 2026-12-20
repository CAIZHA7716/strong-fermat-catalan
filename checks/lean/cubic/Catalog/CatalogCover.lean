import ZeroCase
import Intervals

namespace SFC3.Catalog

def InRange (v : ℕ → ℤ) (lo hi : ℤ) (i : ℕ) : Prop :=
  ∃ start stop, Cross v lo start ∧ Cross v (hi+1) stop ∧ start ≤ i ∧ i < stop

theorem cross_iff {v : ℕ → ℤ} (hm : Monotone v) (y : ℤ) (n : ℕ) :
    Cross v y n ↔ y ≤ v n ∧ (0 < n → v (n-1) < y) := by
  constructor
  · intro h
    refine ⟨(h n).mp le_rfl,fun hn => ?_⟩
    have := h (n-1)
    omega
  · rintro ⟨h,h'⟩ i
    refine ⟨fun hi => h.trans (hm hi),fun hy => ?_⟩
    by_contra! bad
    have := (hy.trans (hm (show i ≤ n-1 by omega))).not_gt
    exact this (h' (by omega))

theorem Convex.inRange_iff {f : ℤ → ℤ} {s : ℤ} (h : Convex f s)
    (side : Bool) (lo hi : ℤ) (i : ℕ) :
    InRange (fun j => f (ray (pivot f s) side j)) lo hi i ↔
      lo ≤ f (ray (pivot f s) side i) ∧ f (ray (pivot f s) side i) ≤ hi := by
  constructor
  · rintro ⟨_,_,hs,he,hh⟩
    exact (range_iff hs he i).mp hh
  · intro hh
    obtain ⟨start,hs⟩ := h.cross side lo
    obtain ⟨stop,he⟩ := h.cross side (hi+1)
    exact ⟨start,stop,hs,he,(range_iff hs he i).mpr hh⟩

def idx (a b c : ℤ) := ray (pivot (Q a b c) (inc a))

def Hit (x a b c z d : ℤ) : Prop :=
  ∃ (side : Bool) (i : ℕ),
    z = t a b c (idx a b c side i) ∧ d = Q a b c (idx a b c side i) ∧
    let v := fun j => Q a b c (idx a b c side j)
    let n := need a (b^2-a*c)
    InRange v (-x) (-n) i ∨ InRange v n x i

variable {x a b c z d : ℤ} {G : Cubic ℤ}

theorem hit_iff (ha : 0 < a) (hg : Guard a b c) :
    Hit x a b c z d ↔ (Cubic.mk a b c z).delta = 4*d ∧ bands (need a (b^2-a*c)) x d := by
  have cv := Q_convex ha hg
  simp only [Hit,idx,cv.inRange_iff]
  constructor
  · rintro ⟨side,i,rfl,rfl,h⟩
    exact ⟨delta_Q hg _,h⟩
  · rintro ⟨e,h⟩
    obtain ⟨_,k,rfl,rfl⟩ := delta_iff.mp e
    obtain ⟨side,i,rfl⟩ := ray_cover (pivot (Q a b c) (inc a)) k
    exact ⟨side,i,rfl,rfl,h⟩

structure Visit (x d : ℤ) (G : Cubic ℤ) : Prop where
  pos : 0 < G.A
  limit : 27*G.A^4 ≤ 256*x
  bRange : 0 ≤ G.B ∧ G.B ≤ G.A/2
  cRange : ∃ side i, G.C = ray (G.B^2/G.A+1) side i ∧
    ∀ j ≤ i, 3*(G.B^2-G.A*ray (G.B^2/G.A+1) side j)^2 ≤ 4*x
  guard : Guard G.A G.B G.C
  hit : Hit x G.A G.B G.C G.D d

/-- Exact arithmetic coverage of the positive loop, before the squarefree filter. -/
theorem positive_iff :
    Visit x d G ↔ Candidate d G ∧ 0 < G.A ∧ d ≠ 0 ∧ |d| ≤ x := by
  constructor
  · intro v
    have ⟨e,h⟩ := (hit_iff v.pos v.guard).mp v.hit
    have ⟨hn,hx,ha,hu⟩ := bands_iff.mp h
    have hb := v.bRange
    exact ⟨⟨e,ha,hu,Or.inr ⟨v.pos,by omega,by omega⟩⟩,v.pos,hn,hx⟩
  · rintro ⟨h,ha,hn,hx⟩
    have hg : Guard G.A G.B G.C := Cubic.even_BC h.delta
    have hw := h.window
    unfold Window at hw
    have hua := h.boundA
    have huu := h.boundU
    refine ⟨ha,by omega,by omega,C_prefix ha G.B G.C x ?_,hg,?_⟩
    · unfold Cubic.U at huu
      omega
    · exact (hit_iff ha hg).mpr ⟨h.delta,bands_iff.mpr ⟨hn,hx,hua,huu⟩⟩

/-- Both signs and both branches. The second zero row must pass the U bound. -/
theorem catalog_iff (hd : d ≠ 0) (sf : Squarefree d.natAbs) (hx : |d| ≤ x) :
    Candidate d G ↔
      (G = ⟨0,1,0,d⟩ ∨ (d%8 = 5 ∧ 12 ≤ |d| ∧ G = ⟨0,2,1,(d+3)/8⟩)) ∨ Visit x d G := by
  rw [← zero_iff hd sf,positive_iff]
  constructor
  · intro h
    rcases h.window with hw|hw
    · exact Or.inl ⟨h,hw.1⟩
    · exact Or.inr ⟨h,hw.1,hd,hx⟩
  · rintro (h|h) <;> exact h.1

end SFC3.Catalog
