import ThirteenPay

/-! Active clusters for all odd primes. The case q=3 receives the
coordinate correction on the short flags, and requires the shifted
zero-weight reading on each inactive root. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Thirteen
open Jet Fibre Fibre.Test

variable {K E : Type} [Field K] [Field E] [CharZero K]
    {B C x q : ℕ} {t : ℤ} (a : View K E q t C) {G : Quad → ℝ}

theorem odd_positive (rules : Rules) (hq : q.Prime) (h₂ : q≠2)
    (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B) (hC : C.factorization q=0)
    (hm : 3≤B.factorization q)
    (pairs : Paired a.X) (cols : Inputs a B G)
    (orders : ∀ i, Eqv a.v (a.W i-1) (B.factorization q:ℝ) ∨ Eqv a.v (a.W i-1) 0)
    (near : q=3 → ∀ i k, Eqv a.v (a.W i-1) 0 → Near a.v a.z a.w (a.X i k))
    (other : ∀ i k, Eqv a.v (a.W i-1) 0 →
      InChart a.j a.z a.w (a.X i k) (if q=3 then 7/6 else 0)) :
    Charge a B G := by
  have s := normal_at a.normal
  unfold At at s
  rw [ite_eq_right h₂] at s
  let m : ℝ := B.factorization q
  have hm' : 3≤m := by unfold m;exact_mod_cast hm
  have hj := ratio_val a.normal hb hc ht
  rw [hC,Nat.cast_zero,sub_zero] at hj
  have r := rational_law a.j a.normal hq
  obtain ⟨σ,hσ⟩ := a.roots.group_one s hj (r:=m) (u:=0) (by unfold m;ring) orders
  have h (i : Fin 4) (hi : i=0) : Eqv a.v (a.W (σ i)-1) (m+0) ∧ 0<m ∧
      Log a.j (a.W (σ i)-1) (-1) := by
    have hv := hσ i
    rw [ite_eq_left hi] at hv
    exact ⟨hv.shift (by ring),by linarith,
      deep_gap s r (a.roots.fibre _) hj (ratio_log r hj) hv (by linarith)⟩
  obtain ⟨τ,hτ⟩ := a.roots.orient pairs s r σ (fun i => i=0) (fun _ => m) h
  unfold Charge
  rw [hC]
  apply permute τ (odd_le h₂ hm)
  intro i
  by_cases hi : i.1=0
  · obtain ⟨hx,hl⟩ := (hτ i).2 hi
    rw [quadPay,ite_eq_left hi,oddActive]
    by_cases h₃ : q=3
    · subst q
      rw [ite_eq_left rfl]
      have he : (if i.2.1 then 0 else 1/2) ≤ a.adjust (τ i) := by
        split
        · exact a.adjust_pos _
        · next h' =>
            have hh : i.2.1=false := by exact Bool.eq_false_iff.mpr h'
            rw [hh] at hx
            unfold View.adjust
            rw [a.pair.canonical.2]
            exact short_extra (normal_at a.normal) a.pair.canonical.1 (by linarith : 2≤m) hx
      exact (cols (τ i)).readThree i.2.1 hq he hm'
        (flag_three a.j a.normal a.pair.canonical.1 (by linarith : 2≤m) hx hl)
    rw [ite_eq_right h₃]
    have hy := flag_other a.j a.normal h₃ a.pair.canonical.1 (by linarith : 1≤m) hx hl
    have hy' : Located a.j a.z (a.X (τ i).1 (τ i).2) i.2.1 (3+(m-3)) (3+(m-3)-1) := by
      rw [show 3+(m-3)=m by ring]
      exact hy
    exact (cols (τ i)).readRegular i.2.1 (r:=m-3) hq (a.adjust_pos _)
      (by linarith) (Or.inr rfl) hy'
  have hd := hσ i.1
  rw [ite_eq_right hi,← (hτ i).1] at hd
  rw [quadPay,ite_eq_right hi]
  exact (cols (τ i)).idle rules hq h₂ a.pair (a.adjust_pos _)
    (other _ (τ i).2 hd) (by split <;> norm_num)
    (fun h₃ => ⟨by rw [ite_eq_left h₃];norm_num,near h₃ _ _ hd⟩)

theorem good (rules : Rules) (u : View K E q t C) {G : Quad → ℝ} (hq : q.Prime)
    (h₂ : q≠2) (h₃ : q≠3) (hb : 0<B) (hc : 0<C) (ha : 0<x)
    (ht : t.natAbs=B) (heq : ((C:ℤ)-t).natAbs=x^2) (hC : C.factorization q=0)
    (hB : B.factorization q=0 ∨ 3≤B.factorization q)
    (pairs : Paired u.X) (cols : Inputs u B G) :
    Charge u B G := by
  have s := good_scale u.normal h₂ h₃
  have aux (x) (h : Reg u.j x 0) : InChart u.j u.z u.w x 0 := by
    unfold InChart;rw [neg_zero]
    exact chart_unit s u.pair h.1 h.2 le_rfl
  rcases hB with h|h
  · apply constant
    intro i
    have hi := aux _ (good_unit u.normal hq h₂ h₃ hb hc ha ht heq h hC u.j
      (u.roots.six_fibre i.1 i.2))
    have hr := (cols i).idle rules hq h₂ u.pair (u.adjust_pos i) hi le_rfl
      (fun h₃' => (h₃ h₃').elim)
    simpa [required,h,hC,idle,h₂,h₃] using hr
  have hm : 3≤(B.factorization q:ℝ) := by exact_mod_cast h
  have hj := ratio_val u.normal hb hc ht
  rw [hC,Nat.cast_zero,sub_zero] at hj
  apply odd_positive u rules hq h₂ hb hc ht hC h pairs cols
  · intro i
    exact (good_orders s (u.roots.fibre i) hj (by linarith)).imp And.left And.left
  · exact fun h => (h₃ h).elim
  intro i k hi
  rw [ite_eq_right h₃]
  exact aux _ (nine_regular s (u.roots.six_fibre i k) hj hm
    (ratio_log (rational_law u.j u.normal hq) hj) (by rw [u.roots.six];exact hi))

end FC.Thirteen
#print axioms FC.Thirteen.odd_positive
#print axioms FC.Thirteen.good
