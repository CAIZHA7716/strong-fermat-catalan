import Elimination

namespace SFC3.Contact
open Polynomial

variable {A k : Type*} [CommRing A] [CommRing k] {π : A →+* k}
  {f g : Plane A} {V : A[X]} {c : A} {n m : ℕ}

noncomputable def extend (V : A[X]) (n : ℕ) (c : A) := V + X^n*C c

theorem extend_origin (hV : V.coeff 0 = 0) (hn : 0 < n) (c : A) :
    (extend V n c).coeff 0 = 0 := by
  rw [extend,coeff_add,hV,coeff_X_pow_mul',ite_eq_right hn.not_ge,add_zero]

theorem correction (f : Plane A) (V : A[X]) (n : ℕ) (c : A) :
    ∃ q : Plane A, Difference f V q ∧
      f.eval (extend V n c) = f.eval V + X^n*(C c*q.eval (extend V n c)) := by
  obtain ⟨q,hq⟩ := difference_exists f V
  refine ⟨q,hq,?_⟩
  have h := hq.eval_at (extend V n c)
  rw [show extend V n c - V = X^n*C c by rw [extend,add_sub_cancel_left],mul_assoc] at h
  exact (sub_eq_iff_eq_add'.mp h)

theorem stable (f : Plane A) (V : A[X]) (c : A) {i : ℕ} (hi : i < n) :
    (f.eval (extend V n c)).coeff i = (f.eval V).coeff i := by
  obtain ⟨_,_,he⟩ := correction f V n c
  rw [he,coeff_add,coeff_X_pow_mul',ite_eq_right hi.not_ge,add_zero]

theorem next_coeff (f : Plane A) (hV : V.coeff 0 = 0) (hn : 0 < n) (c : A) :
    (f.eval (extend V n c)).coeff n = (f.eval V).coeff n + c*slope f := by
  obtain ⟨q,hq,he⟩ := correction f V n c
  rw [he,coeff_add,coeff_X_pow_mul',ite_eq_left (le_refl n),Nat.sub_self,coeff_C_mul,
    graph_origin (extend_origin hV hn c),hq.origin hV]

/-- Division in the program is recorded as a multiplication identity in A. -/
def Update (f : Plane A) (V : A[X]) (n : ℕ) (c : A) : Prop :=
  c*slope f = -(f.eval V).coeff n

theorem update_iff (f : Plane A) (hV : V.coeff 0 = 0) (hn : 0 < n) (c : A) :
    Update f V n c ↔ (f.eval (extend V n c)).coeff n = 0 := by
  rw [Update,next_coeff f hV hn c,add_comm,eq_neg_iff_add_eq_zero]

theorem update_unique (hu : IsUnit (slope f)) (V : A[X]) (n : ℕ) :
    ∃! c, Update f V n c := by
  obtain ⟨u,he⟩ := hu
  unfold Update
  rw [← he]
  refine ⟨-(f.eval V).coeff n * ↑u⁻¹,by dsimp only; rw [mul_assoc,Units.inv_mul,mul_one],?_⟩
  intro c hc
  rw [← hc,mul_assoc,Units.mul_inv,mul_one]

/-- The next step is taken only if the previous g coefficient is exactly zero.
    At the first step this is g(0,0) = 0. -/
inductive Steps (f g : Plane A) : ℕ → A[X] → Prop
  | start (hf : point f 0 0 = 0) : Steps f g 0 0
  | step {n : ℕ} {V : A[X]} {c : A} (prev : Steps f g n V)
      (skip : (g.eval V).coeff n = 0) (next : Update f V (n+1) c) :
      Steps f g (n+1) (extend V (n+1) c)

theorem Steps.invariant (h : Steps f g m V) :
    V.coeff 0 = 0 ∧ (∀ i ≤ m, (f.eval V).coeff i = 0) ∧
      (∀ i < m, (g.eval V).coeff i = 0) := by
  induction h with
  | start hf =>
    refine ⟨by simp,?_,by simp⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi,graph_origin (by simp : (0:A[X]).coeff 0 = 0)]
    exact hf
  | @step n V c prev skip next ih =>
    obtain ⟨hV,hf,hg⟩ := ih
    refine ⟨extend_origin hV (Nat.succ_pos _) _,?_,?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl|lt
      · exact (update_iff f hV (Nat.succ_pos n) c).mp next
      · rw [stable f V c lt]
        exact hf i (Nat.le_of_lt_succ lt)
    · intro i hi
      rw [stable g V c hi]
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · exact skip
      · exact hg i lt

theorem Steps.certify (h : Steps f g m V) (hm : 0 < m) (hd : π (slope f) ≠ 0)
    (lead : π ((g.eval V).coeff m) ≠ 0) : Certificate π f g V m := by
  obtain ⟨hV,hf,hg⟩ := h.invariant
  exact ⟨hm,hV,hd,hf,hg,lead⟩

theorem order_unique [IsDomain A] [IsDomain k] {s t : A}
    (h : Steps f g m V) (hm : 0 < m) (hd : π (slope f) ≠ 0)
    (lead : π ((g.eval V).coeff m) ≠ 0) (hs : π s = 0) (ht : π t = 0) :
    point f s t = 0 ∧ point g s t = 0 ↔ s = 0 ∧ t = 0 :=
  (h.certify hm hd lead).iff_origin hs ht

end SFC3.Contact
