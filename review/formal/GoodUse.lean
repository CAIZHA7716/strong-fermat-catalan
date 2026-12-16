import OddUse

/-! At primes outside 2 and 3 the passive blocks are regular.
The active block, if present, is provided by View.odd_positive. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Jet
open Fibre Fibre.Test Gain
variable {K E : Type} [Field K] [Field E] [CharZero K] {v : Val K}
    {B C a q : ℕ} {x : K} {t : ℤ}

omit [CharZero K] in
theorem good_scale (hv : Normal v q) (h₂ : q≠2) (h₃ : q≠3) :
    Scale v 0 0 := by simpa [At,h₂,h₃] using normal_at hv

theorem good_unit (hv : Normal v q) (hq : q.Prime) (h₂ : q≠2) (h₃ : q≠3)
    (hb : 0<B) (hc : 0<C) (ha : 0<a) (ht : t.natAbs=B)
    (heq : ((C:ℤ)-t).natAbs=a^2) (hB : B.factorization q=0)
    (hC : C.factorization q=0) (j : Lift v E)
    (hf : Poles.fibre (x^6) (((t:ℚ)/C:ℚ):K)) :
    Reg j x 0 := by
  have s := good_scale hv h₂ h₃
  have hj := ratio_val hv hb hc ht
  rw [hB,hC,Nat.cast_zero,sub_zero] at hj
  have hw := fibre_unit s hf hj le_rfl
  have hy : Eqv v (9-x^6) 0 := by
    rcases good_orders s hf hj le_rfl with h|h
    · exact h.2
    · exact h.2.shift (by norm_num)
  have hn := pow_ne_zero 3 (hw.unit_root (by decide)).ne
  rw [show x^6=(x^3)^2 by ring] at hf
  have hr := unit_regular s hw hy (eta_ratio j hv hq h₂ hc hC ha heq hn hf)
  simpa only [neg_zero] using hr

theorem View.good (u : View K E q t C) {G : Quad → ℝ} (hq : q.Prime)
    (h₂ : q≠2) (h₃ : q≠3) (hb : 0<B) (hc : 0<C) (ha : 0<a)
    (ht : t.natAbs=B) (heq : ((C:ℤ)-t).natAbs=a^2) (hC : C.factorization q=0)
    (hB : B.factorization q=0 ∨ 3≤B.factorization q)
    (pairs : Paired u.X) (cols : u.readings B G) :
    Measured B C q G u.adjust := by
  have s := good_scale u.normal h₂ h₃
  have aux (x) (h : Reg u.j x 0) : InChart u.j u.z u.w x 0 := by
    unfold InChart;rw [neg_zero]
    exact chart_unit s u.pair h.1 h.2 le_rfl
  rcases hB with h|h
  · apply u.odd_zero hq h₂ h hC cols
    intro i k
    rw [ite_eq_right h₃]
    exact aux _ (good_unit u.normal hq h₂ h₃ hb hc ha ht heq h hC u.j (u.roots.six_fibre i k))
  have hm : 3≤(B.factorization q:ℝ) := by exact_mod_cast h
  have hj := ratio_val u.normal hb hc ht
  rw [hC,Nat.cast_zero,sub_zero] at hj
  apply u.odd_positive hq h₂ hb hc ht hC h pairs cols
  · intro i
    exact (good_orders s (u.roots.fibre i) hj (by linarith)).imp And.left And.left
  intro i k hi
  rw [ite_eq_right h₃]
  exact aux _ (nine_regular s (u.roots.six_fibre i k) hj hm
    (ratio_log (rational_law u.j u.normal hq) hj) (by rw [u.roots.six];exact hi))

end FC.Jet
#print axioms FC.Jet.good_unit
#print axioms FC.Jet.View.good
