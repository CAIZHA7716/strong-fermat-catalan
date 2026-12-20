import Variations
import Rank
import Mathlib.Tactic.FieldSimp

namespace SFC3.Signs

@[ext] structure Coeff (R : Type*) where
  a : R
  b : R
  c : R
  d : R

def eval {R : Type*} [CommRing R] (j : Coeff R) (x : R) :=
  j.a*x^3+j.b*x^2+j.c*x+j.d

def value {R : Type*} [CommRing R] (j : Coeff R) (u v : R) :=
  j.a*u^3+j.b*u*u*v+j.c*u*v*v+j.d*v^3

def vals {R : Type*} [CommRing R] (j : Coeff R) (u v : R) :=
  [value j u v,3*j.a*u*u+2*j.b*u*v+j.c*v*v,3*j.a*u+j.b*v,j.a]

def right {R : Type*} [CommRing R] [LT R] [DecidableLT R] [DecidableEq R]
    (j : Coeff R) (u v : R) (n : ℕ) : ℕ × ℕ :=
  (if n = 1 then (if j.a * value j u v < 0 then 1 else 0) else changes 0 (vals j u v),
   if value j u v = 0 then 1 else 0)

inductive Roots (j : Coeff ℝ) : List ℝ → Prop where
  | single (α : ℝ) (q : ℝ → ℝ) (ha : j.a ≠ 0) (hp : ∀ x, 0 < q x)
      (e : ∀ x, eval j x = j.a*(x-α)*q x) : Roots j [α]
  | two (α β : ℝ) (lt : α < β) (hb : j.b ≠ 0)
      (e : ∀ x, eval j x = j.b*(x-α)*(x-β)) : Roots j [α,β]
  | three (α β γ : ℝ) (h : α < β) (k : β < γ) (ha : j.a ≠ 0)
      (e : ∀ x, eval j x = j.a*(x-α)*(x-β)*(x-γ)) : Roots j [α,β,γ]

variable {j : Coeff ℝ} {u v : ℝ} {l : List ℝ}

theorem Roots.ordered (h : Roots j l) : l.Pairwise (· < ·) := by
  cases h with
  | single => simp
  | two α β lt => simp [lt]
  | three α β γ e f => simp [e,f,e.trans f]

theorem Roots.complete (h : Roots j l) (x : ℝ) : eval j x = 0 ↔ x ∈ l := by
  cases h with
  | single α q ha hp e => simp [e,ha,(hp x).ne',sub_eq_zero]
  | two α β lt hb e => simp [e,hb,sub_eq_zero]
  | three α β γ h k ha e => simp [e,ha,sub_eq_zero,or_assoc]

theorem value_eq (j : Coeff ℝ) (u : ℝ) (hv : 0 < v) :
    value j u v = v^3 * eval j (u/v) := by
  unfold value eval
  field_simp

theorem eval_ext {k : Coeff ℝ} (e : ∀ x, eval j x = eval k x) : j = k := by
  have h0 := e 0
  have h1 := e 1
  have hm := e (-1)
  have h2 := e 2
  unfold eval at h0 h1 hm h2
  ext <;> linarith only [h0,h1,hm,h2]

theorem drop_last_zero (p : ℝ) (xs : List ℝ) :
    changes p (xs ++ [0]) = changes p xs := by
  induction xs generalizing p with
  | nil => simp [changes]
  | cons x xs ih => simp only [List.cons_append,changes,ih]

theorem shifted_two {α β : ℝ} (hv : 0 < v) (lt : α < β) (hb : j.b ≠ 0)
    (e : ∀ x, eval j x = j.b*(x-α)*(x-β)) :
    changes 0 (vals j u v) = above [α,β] (u/v) := by
  have he : j = ⟨0,j.b,-j.b*(α+β),j.b*α*β⟩ := by
    apply eval_ext
    intro x
    rw [e]
    simp only [eval]
    ring
  let A := u-v*α
  let B := u-v*β
  have h : vals j u v = ([A*B,A+B,1] ++ [0]).map (fun z => (j.b*v)*z) := by
    conv => lhs; rw [he]
    simp only [vals,value,A,B,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.cons.injEq,and_true]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  have hs := scale (mul_ne_zero hb hv.ne') 0 ([A*B,A+B,1] ++ [0])
  rw [mul_zero,drop_last_zero] at hs
  have hab : B < A := sub_lt_sub_left (mul_lt_mul_of_pos_left lt hv) _
  rw [h,hs,two_roots hab]
  simp [above,tally,neg,A,B,sub_neg,div_lt_iff₀ hv,mul_comm v,add_comm]

theorem shifted_three {α β γ : ℝ} (hv : 0 < v) (hα : α < β) (hβ : β < γ) (ha : j.a ≠ 0)
    (e : ∀ x, eval j x = j.a*(x-α)*(x-β)*(x-γ)) :
    changes 0 (vals j u v) = above [α,β,γ] (u/v) := by
  have he : j = ⟨j.a,-j.a*(α+β+γ),j.a*(α*β+β*γ+γ*α),-j.a*α*β*γ⟩ := by
    apply eval_ext
    intro x
    rw [e]
    simp only [eval]
    ring
  let A := u-v*α
  let B := u-v*β
  let C := u-v*γ
  have h : vals j u v = [A*B*C,A*B+B*C+C*A,A+B+C,1].map (fun z => j.a*z) := by
    conv => lhs; rw [he]
    simp only [vals,value,A,B,C,List.map_cons,List.map_nil,List.cons.injEq,and_true]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  have hs := scale ha 0 [A*B*C,A*B+B*C+C*A,A+B+C,1]
  rw [mul_zero] at hs
  have hab : B < A := sub_lt_sub_left (mul_lt_mul_of_pos_left hα hv) _
  have hbc : C < B := sub_lt_sub_left (mul_lt_mul_of_pos_left hβ hv) _
  rw [h,hs,three_roots hab hbc]
  simp [above,tally,neg,A,B,C,sub_neg,div_lt_iff₀ hv,mul_comm v,add_assoc]

theorem Roots.right_eq (h : Roots j l) (u : ℝ) (hv : 0 < v) :
    right j u v l.length = (above l (u/v),equal l (u/v)) := by
  have ht : value j u v = 0 ↔ u/v ∈ l := by
    rw [value_eq j u hv,mul_eq_zero,or_iff_right (pow_ne_zero 3 hv.ne'),h.complete]
  unfold right equal
  rw [if_congr ht rfl rfl]
  congr 1
  cases h with
  | single α q ha hp e =>
    have he : j.a * value j u v = (j.a^2*v^3*q (u/v)) * (u/v-α) := by
      rw [value_eq j u hv,e]
      ring
    have pos := mul_pos (mul_pos (sq_pos_of_ne_zero ha) (pow_pos hv 3)) (hp (u/v))
    have iff : j.a * value j u v < 0 ↔ u/v < α := by
      rw [he]
      conv => rhs; rw [← sub_neg]
      exact ⟨fun hl => lt_of_not_ge (fun h => hl.not_ge (mul_nonneg pos.le h)),
        mul_neg_of_pos_of_neg pos⟩
    simp [above,tally,iff]
  | two α β lt hb e => simpa using shifted_two (u := u) hv lt hb e
  | three α β γ h k ha e => simpa using shifted_three (u := u) hv h k ha e

end SFC3.Signs
