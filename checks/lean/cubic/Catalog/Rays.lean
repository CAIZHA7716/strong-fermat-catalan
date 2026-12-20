import Progression

namespace SFC3.Catalog

def pivot (f : ℤ → ℤ) (s : ℤ) := -((f 1 - f 0) / s)
def ray (j : ℤ) (right : Bool) (i : ℕ) : ℤ :=
  if right then j + i else j - 1 - i

theorem ray_cover (j k : ℤ) : ∃ side i, k = ray j side i := by
  rcases lt_or_ge k j with h|h
  · exact ⟨false,(j-1-k).toNat,by simp only [ray,Bool.false_eq_true,↓reduceIte]; omega⟩
  · exact ⟨true,(k-j).toNat,by simp only [ray,↓reduceIte]; omega⟩

structure Convex (f : ℤ → ℤ) (s : ℤ) : Prop where
  pos : 0 < s
  diff : ∀ k, f (k+2) - 2*f (k+1) + f k = s

theorem Q_convex {a b c : ℤ} (ha : 0 < a) (hg : Guard a b c) :
    Convex (Q a b c) (inc a) := ⟨inc_pos ha,second_diff hg⟩

namespace Convex
variable {f : ℤ → ℤ} {s : ℤ}

theorem first (h : Convex f s) (k : ℤ) :
    f (k+1) - f k = f 1 - f 0 + s*k := by
  let P (i : ℤ) := f (i+1) - f i = f 1 - f 0 + s*i
  have iff (i : ℤ) : P i ↔ P (i+1) := by
    unfold P
    rw [show i+1+1 = i+2 by ring,mul_add,mul_one]
    have := h.diff i
    omega
  change P k
  induction k using Int.induction_on with
  | zero => simp [P]
  | succ i ih => exact (iff _).mp ih
  | pred i ih =>
    apply (iff _).mpr
    simpa only [sub_add_cancel] using ih

theorem signs (h : Convex f s) (k : ℤ) :
    (k < pivot f s → f (k+1) < f k) ∧
    (pivot f s ≤ k → f k ≤ f (k+1)) ∧
    (pivot f s < k → f k < f (k+1)) := by
  have he : f 1 - f 0 + s * pivot f s = (f 1 - f 0) % s := by
    unfold pivot
    rw [mul_neg,← sub_eq_add_neg,Int.emod_def]
  have hr := Int.emod_nonneg (f 1 - f 0) h.pos.ne'
  have ht := Int.emod_lt_of_pos (f 1 - f 0) h.pos
  have e := h.first k
  refine ⟨fun hk => ?_,fun hk => ?_,fun hk => ?_⟩
  · have hm := mul_le_mul_of_nonneg_left (show k+1 ≤ pivot f s by omega) h.pos.le
    rw [mul_add,mul_one] at hm
    omega
  · have := mul_le_mul_of_nonneg_left hk h.pos.le
    omega
  · have := mul_lt_mul_of_pos_left hk h.pos
    omega

theorem turn (h : Convex f s) :
    f (pivot f s-1) > f (pivot f s) ∧ f (pivot f s) ≤ f (pivot f s+1) := by
  have hl := (h.signs (pivot f s-1)).1 (by omega)
  rw [sub_add_cancel] at hl
  exact ⟨hl,(h.signs _).2.1 le_rfl⟩

theorem growth (h : Convex f s) (side : Bool) (i : ℕ) :
    f (ray (pivot f s) side i) ≤ f (ray (pivot f s) side (i+1)) ∧
    (0 < i → f (ray (pivot f s) side i) < f (ray (pivot f s) side (i+1))) := by
  let j := pivot f s
  cases side
  · have hl := (h.signs (j-1-↑(i+1 : ℕ))).1 (by unfold j; omega)
    rw [show j-1-↑(i+1 : ℕ)+1 = j-1-i by omega] at hl
    exact ⟨hl.le,fun _ => hl⟩
  · change f (j+i) ≤ f (j+↑(i+1 : ℕ)) ∧ (0 < i → f (j+i) < f (j+↑(i+1 : ℕ)))
    rw [show j+↑(i+1 : ℕ) = j+i+1 by omega]
    have hh := (h.signs (j+i)).2
    exact ⟨hh.1 (by unfold j; omega),fun hi => hh.2 (by unfold j; omega)⟩

theorem mono (h : Convex f s) (side : Bool) :
    Monotone (fun i => f (ray (pivot f s) side i)) :=
  monotone_nat_of_le_succ (fun i => (h.growth side i).1)

theorem unbounded (h : Convex f s) (side : Bool) (y : ℤ) :
    ∃ i, y ≤ f (ray (pivot f s) side i) := by
  let v := fun i => f (ray (pivot f s) side i)
  have aux (i : ℕ) : v 1 + i ≤ v (i+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have : v (i+1) < v (i+1+1) := (h.growth side (i+1)).2 (by omega)
      omega
  refine ⟨(y - v 1).toNat + 1,?_⟩
  exact le_trans (by omega) (aux (y - v 1).toNat)

end Convex

end SFC3.Catalog
