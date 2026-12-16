import TestMark
import FromFibres

/-! Tests on the twenty-four and six marks. The zero-weight inputs are
spectra of pivot lower bounds. No numerical loss or mean is an input.
The positive-weight tests use the isolated integral for the chosen flag. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Fibre.Test
open Gain Refined Local24

def t6 (k q m b : ℕ) (_i : Fin 6) : Check :=
  if m=0 then
    if q=2 ∧ b≠0 then neutral Local6.f2 2 (2/3) (1/3)
    else neutral Local6.f2 q (if q=3 then 1/2 else 0) 0
  else charged Local6.f2 (row6 k q) step6 .short ((m:ℝ)-k) (if q=3 then 1/2 else 0)

theorem test6 {k q m b : ℕ} {g e : ℝ} {i : Fin 6}
    (hp : Nat.Prime q) (v : t6 k q m b i g e) : ask6 k q m b i ≤ g+e := by
  unfold t6 at v
  unfold ask6
  by_cases hz : m=0
  · rw [ite_eq_left hz] at v ⊢
    split at v
    · next h =>
        obtain ⟨hh,he,hv⟩ := v
        obtain ⟨rfl,_⟩ := h
        norm_num only [Nat.cast_ofNat] at hv
        rw [ite_eq_right (by decide : (2:ℕ)≠3)]
        linarith only [he,Zero.f2_all (by norm_num) hh hv]
    · obtain ⟨hh,he,hv⟩ := v
      have h2 : 2≤(q:ℝ) := by exact_mod_cast hp.two_le
      have h := Zero.f2_all h2 hh hv
      split_ifs at h ⊢ <;> linarith only [he,h]
  rw [ite_eq_right hz] at v ⊢
  rw [add_comm]
  simpa only [factor] using charged_bound v

def data2 (b c : ℕ) (i : Quad) : Check :=
  if b=0 then
    if c=0 then neutral f 2 1 0
    else if i.1=0 then neutral f 2 (max 0 (2-((c:ℝ)-6)/6)) 0
    else neutral f 2 (max 0 (2-((c:ℝ)-6)/18)) 0
  else if b=3 then neutral f 2 (1/2) 0
  else if b=6 then duo two24 step24 f 0 0 .short .long i.2.1
  else if i.1=0 then duo regular24 step24 f ((b:ℝ)-7) 0 .short .long i.2.1
  else duo two24 step24 f 0 0 .short .long i.2.1

def data3 (b c : ℕ) (i : Quad) : Check :=
  if b=0 then
    if c=0 then neutral f 3 (5/4) 0
    else if i.1=0 then neutral f 3 (1/2) 0
    else neutral f 3 (max (1/2) (3-1/2-(1/3+(c:ℝ)/18))) 0
  else if i.1=0 then duo three24 step24 f ((b:ℝ)-3) (1/2) .short .long i.2.1
  else neutral f 3 (7/6) 0

def data0 (q b c : ℕ) (i : Quad) : Check :=
  if b=0 then
    if c=0 then neutral f q 0 0
    else if i.1=0 then neutral f q 0 0 else neutral f q (max 0 (1-(c:ℝ)/18)) 0
  else if i.1=0 then duo regular24 step24 f ((b:ℝ)-3) 0 .short .long i.2.1
  else neutral f q 0 0

def t24 (q b c : ℕ) (i : Quad) : Check :=
  if q=2 then data2 b c i else if q=3 then data3 b c i else data0 q b c i

theorem read2 {b c : ℕ} {i : Quad} {g e : ℝ} (v : data2 b c i g e) :
    quadPay (wants2 b c).1 (wants2 b c).2 i ≤ g+e := by
  unfold data2 at v
  unfold quadPay wants2 same flat
  split_ifs at v ⊢ <;>
    first | (have hduo := duo_bound v; simpa only [factor] using hduo) | simpa only [zero_sub] using f_loss2 v

theorem read3 {b c : ℕ} {i : Quad} {g e : ℝ} (v : data3 b c i g e) :
    quadPay (wants3 b c).1 (wants3 b c).2 i ≤ g+e := by
  unfold data3 at v
  unfold quadPay wants3 same flat
  split_ifs at v ⊢ <;>
    first | (have hduo := duo_bound v; simpa only [factor] using hduo) | simpa only [zero_sub] using f_loss3 v

theorem read0 {q b c : ℕ} {i : Quad} {g e : ℝ} (hq : 5≤(q:ℝ)) (v : data0 q b c i g e) :
    quadPay (wants0 b c).1 (wants0 b c).2 i ≤ g+e := by
  unfold data0 at v
  unfold quadPay wants0 same flat
  split_ifs at v ⊢ <;>
    first | (have hduo := duo_bound v; simpa only [factor] using hduo) | (have h := f_good hq v; dsimp only; linarith only [h])

theorem test24 {q b c : ℕ} {i : Quad} {g e : ℝ} (hp : Nat.Prime q)
    (v : t24 q b c i g e) : ask24 q b c i ≤ g+e := by
  unfold t24 at v
  unfold ask24 asks24
  split_ifs at v ⊢
  · exact read2 v
  · exact read3 v
  · exact read0 (large hp (by assumption) (by assumption)) v

structure Source23 : Prop where
  cover24 : ∀ a b c n : ℕ, 17 ≤ n → Primitive (a^2) (b^3) (c^n) →
    mx (a^2) (b^3) (c^n) ≤ 2*b^3 →
    ∀ t : ℤ, t.natAbs=b^3 → ((c^n:ℕ)-t:ℤ).natAbs=a^2 → All24 t (c^n) →
    Admits (b^3) (c^n) (arch24 t (c^n)) (Fees.fee Fees.F) t24
  cover6 : ∀ a b c n : ℕ, 17 ≤ n → Primitive (a^2) (b^3) (c^n) →
    b^3<c^n → (a^2+b^3=c^n ∨ b^3+c^n=a^2) → All6 →
    Admits (c^n) (b^3) (outer6 (a^2) (c^n)) (Fees.fee Fees.F2) (t6 17)

theorem outer23 (s : Source23) : Outer23 where
  cover24 := by
    intro a b c n hn hp hm t hb ha hall
    exact realize (s.cover24 a b c n hn hp hm t hb ha hall) (fun _ h _ _ _ => test24 h)
  cover6 := by
    intro a b c n hn hp hb he hall
    exact realize (s.cover6 a b c n hn hp hb he hall) (fun _ h _ _ _ => test6 h)

end FC.Fibre.Test
#print axioms FC.Fibre.Test.outer23
