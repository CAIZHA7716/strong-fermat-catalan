import Rays

namespace SFC3.Catalog

def need (a u : ℤ) := max 1 (max ((27*a^4+255)/256) ((3*u^2+3)/4))

def bands (lo x d : ℤ) : Prop := (-x ≤ d ∧ d ≤ -lo) ∨ (lo ≤ d ∧ d ≤ x)

theorem bands_iff {a u d x : ℤ} :
    bands (need a u) x d ↔ d ≠ 0 ∧ |d| ≤ x ∧ 27*a^4 ≤ 256*|d| ∧ 3*u^2 ≤ 4*|d| := by
  unfold bands need
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos h]
    omega

theorem small_box {d : ℤ} {G : Cubic ℤ} (h : Candidate d G) (hd : |d| ≤ 138250) :
    G.A ≤ 33 ∧ |G.U| ≤ 429 := by
  constructor
  · by_contra! bad
    have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 34) (show 34 ≤ G.A by omega) 4
    linarith only [this,h.boundA,hd]
  · by_contra! bad
    have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 430) (show 430 ≤ |G.U| by omega) 2
    rw [sq_abs] at this
    linarith only [this,h.boundU,hd]

/-- The two C loops can stop at the first failure of their squared bound. -/
theorem C_mono {a : ℤ} (ha : 0 < a) (b : ℤ) (side : Bool) :
    Monotone (fun i => (b^2 - a * ray (b^2/a+1) side i)^2) := by
  intro i j hij
  have hm := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ j by omega) ha.le
  have he := Int.emod_def (b^2) a
  have hl := Int.emod_nonneg (b^2) ha.ne'
  have hu := Int.emod_lt_of_pos (b^2) ha
  have hi := mul_nonneg ha.le (Int.natCast_nonneg i)
  cases side
  · simp only [ray,Bool.false_eq_true,↓reduceIte,add_sub_cancel_right,mul_sub]
    exact pow_le_pow_left₀ (by omega) (by omega) 2
  · simp only [ray,↓reduceIte,mul_add,mul_one]
    rw [← neg_sq,← neg_sq (b^2 - (a*(b^2/a)+a+a*j))]
    exact pow_le_pow_left₀ (by omega) (by omega) 2

theorem C_prefix {a : ℤ} (ha : 0 < a) (b c x : ℤ)
    (hu : 3*(b^2-a*c)^2 ≤ 4*x) :
    ∃ side i, c = ray (b^2/a+1) side i ∧
      ∀ j ≤ i, 3*(b^2-a*ray (b^2/a+1) side j)^2 ≤ 4*x := by
  obtain ⟨side,i,rfl⟩ := ray_cover (b^2/a+1) c
  refine ⟨side,i,rfl,fun j hj => ?_⟩
  exact (mul_le_mul_of_nonneg_left (C_mono ha b side hj) (by decide : (0:ℤ) ≤ 3)).trans hu

/-- Abstract specification of the first crossing, independent of how it is found. -/
def Cross (v : ℕ → ℤ) (y : ℤ) (start : ℕ) : Prop :=
  ∀ i, start ≤ i ↔ y ≤ v i

theorem Convex.cross {f : ℤ → ℤ} {s : ℤ} (h : Convex f s) (side : Bool) (y : ℤ) :
    ∃ start, Cross (fun i => f (ray (pivot f s) side i)) y start := by
  let ex := h.unbounded side y
  refine ⟨Nat.find ex,fun i => ⟨fun hi => ?_,fun hy => Nat.find_min' ex hy⟩⟩
  exact (Nat.find_spec ex).trans (h.mono side hi)

theorem range_iff {v : ℕ → ℤ} {lo hi : ℤ} {start stop : ℕ}
    (hs : Cross v lo start) (he : Cross v (hi+1) stop) (i : ℕ) :
    (start ≤ i ∧ i < stop) ↔ lo ≤ v i ∧ v i ≤ hi := by
  have := hs i
  have := he i
  omega

end SFC3.Catalog
