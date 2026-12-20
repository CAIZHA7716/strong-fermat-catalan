import CountBand

namespace SFC3.Complete
open Signs SFC3.Count

/-- Witnesses grouped by interval and then indexed from 0 to count-1. -/
structure Segment (j : Coeff ℤ) where
  lo : ℤ
  hi : ℤ
  rows : Fin (count j) → ℤ × ℤ

variable {j : Coeff ℤ} {K Y s x y : ℤ} {l : List (Segment j)}

def Segment.Valid (t : Segment j) (K Y : ℤ) : Prop :=
  1 ≤ t.lo ∧ t.lo ≤ t.hi ∧ t.hi ≤ Y ∧ 2*t.hi ≤ K*t.lo^2 ∧
    ∀ i, 0 < (t.rows i).2 ∧ (t.rows i).2 ≤ 2*t.hi ∧
      Int.gcd (t.rows i).1 (t.rows i).2 = 1 ∧
      bracket j i.val (t.rows i).1 (t.rows i).2 (2*t.hi) (count j)

def Chain (K Y : ℤ) : ℤ → List (Segment j) → Prop
  | s, [] => Y < s
  | s, t :: ts => t.lo = s ∧ t.Valid K Y ∧ Chain K Y (t.hi+1) ts

def Hit (l : List (Segment j)) (x y : ℤ) : Prop :=
  ∃ t ∈ l, ∃ i, t.rows i = (x,y) ∧ t.lo ≤ (t.rows i).2 ∧ (t.rows i).2 ≤ t.hi

def Output (l : List (Segment j)) (x y : ℤ) : Prop :=
  (x = 1 ∧ y = 0 ∧ |j.a| = 1) ∨ (Hit l x y ∧ |value j x y| = 1)

theorem step_size (hk : 2 ≤ K) (hs : 1 ≤ s) (hy : s ≤ Y) :
    let r := min Y (K*s^2/2)
    s ≤ r ∧ r ≤ Y ∧ 2*r ≤ K*s^2 := by
  have he : 2*s ≤ K*s^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg s),
      mul_nonneg (show 0 ≤ s by omega) (show 0 ≤ s-1 by omega)]
  dsimp
  omega

theorem Chain.cover (h : Chain K Y s l) (hs : s ≤ y) (hy : y ≤ Y) :
    ∃ t ∈ l, t.Valid K Y ∧ t.lo ≤ y ∧ y ≤ t.hi := by
  induction l generalizing s with
  | nil => rw [Chain] at h; omega
  | cons t ts ih =>
    rw [Chain] at h
    rcases h with ⟨rfl,hv,ht⟩
    rcases le_or_gt y t.hi with hle|hgt
    · exact ⟨t,List.mem_cons_self,hv,hs,hle⟩
    obtain ⟨u,hu,he⟩ := ih ht (by omega)
    exact ⟨u,List.mem_cons_of_mem _ hu,he⟩

theorem Chain.hit (h : Chain K Y 1 l) (hk : 2 ≤ K) (hd : disc j ≠ 0)
    (hy : 1 ≤ y) (hu : y ≤ Y) (hc : Int.gcd x y = 1)
    (near : ∃ α : ℝ, eval j.real α = 0 ∧ 2*(K:ℝ)*(y:ℝ)^3*|(x:ℝ)/y-α| < 1) :
    Hit l x y := by
  obtain ⟨t,ht,⟨h₁,_,_,h₂,ok⟩,hlo,hhi⟩ := h.cover hy hu
  have band : Bands.Interval K t.lo t.hi :=
    ⟨by exact_mod_cast hk,by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  exact ⟨t,ht,verify_counted_band hd band hlo hhi hc t.rows ok near⟩

theorem Output.first_of_zero (hz : count j = 0) (ho : Output l x y) :
    x = 1 ∧ y = 0 ∧ |j.a| = 1 := by
  rcases ho with h|⟨⟨t,_,i,_⟩,_⟩
  · exact h
  · have := i.isLt
    omega

theorem Output.nonempty_count (ho : Output l x y) : 0 < count j := by
  by_contra! h
  have hz : count j = 0 := by omega
  have ha := (ho.first_of_zero hz).2.2
  have hn : j.a ≠ 0 := by intro he; simp [he] at ha
  simp [count,hn] at hz
  split at hz <;> omega

end SFC3.Complete
