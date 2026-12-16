import Orient24
import DyadicUse

/-! All orders of the cube at 2. Only the single block selected by
evaluation at 1 changes its depth as soon as the order exceeds 6. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Jet.View
open Fibre Fibre.Test Gain

variable {K E : Type} [Field K] [Field E] [CharZero K]
    {B C x b : ℕ} {t : ℤ} (a : View K E 2 t C) {G : Quad → ℝ}

theorem dyadic_high (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B)
    (hB : B.factorization 2=6 ∨ 9≤B.factorization 2) (hC : C.factorization 2=0)
    (pairs : Paired a.X) (cols : a.readings B G) : Measured B C 2 G a.adjust := by
  have s : Scale a.v 1 0 := normal_at a.normal
  have r := rational_law a.j a.normal Nat.prime_two
  have hj := ratio_val a.normal hb hc ht
  rw [hC,Nat.cast_zero,sub_zero] at hj
  have hn : (t:ℚ)/C≠0 := by intro h;apply hj.ne;rw [h,Rat.cast_zero]
  let m : ℝ := B.factorization 2
  have hm : m=6 ∨ 9≤m := by unfold m;exact_mod_cast hB
  obtain ⟨σ,hσ⟩ := a.roots.dyadic s hj hm
  let D := fun i : Fin 4 => if i=0 then m-4 else (2:ℝ)
  have hd (i) : 1<D i := by unfold D;split <;> rcases hm with h|h <;> linarith
  have h (i : Fin 4) (_ : True) : Eqv a.v (a.W (σ i)-1) (D i+1) ∧ 1<D i ∧
      Log a.j (a.W (σ i)-1) (-1) := by
    exact ⟨(hσ i).shift (by unfold D m;split <;> ring),hd i,
      deep_two s r (a.roots.fibre _) hj hm (r _ hn)⟩
  obtain ⟨τ,hτ⟩ := a.roots.orient pairs s r σ (fun _ => True) D h
  refine ⟨τ,fun i => ?_⟩
  obtain ⟨hx,hl⟩ := (hτ i).2 trivial
  have hy := flag_other a.j a.normal (by decide) a.pair.canonical.1 (hd _).le hx hl
  have hs : B.factorization 2≠0 := by omega
  have hs' : B.factorization 2≠3 := by omega
  simp only [t24,data2,ite_eq_left rfl,ite_eq_right hs,ite_eq_right hs']
  by_cases he : B.factorization 2=6
  · rw [ite_eq_left he]
    rw [show D i.1=2 by unfold D m;rw [he];split <;> norm_num] at hy
    norm_num at hy
    exact (cols _).two Nat.prime_two (a.adjust_pos _) hy
  rw [ite_eq_right he]
  by_cases hi : i.1=0
  · rw [ite_eq_left hi]
    have hh : 9≤m := by unfold m;exact_mod_cast hB.resolve_left he
    rw [show D i.1=3+(m-7) by unfold D;rw [ite_eq_left hi];ring] at hy
    exact (cols _).regular Nat.prime_two (a.adjust_pos _) (by change 0≤m-7;linarith) (Or.inl rfl) hy
  rw [ite_eq_right hi]
  rw [show D i.1=2 by unfold D;rw [ite_eq_right hi]] at hy
  norm_num at hy
  exact (cols _).two Nat.prime_two (a.adjust_pos _) hy

theorem dyadic (hb : 0<b^3) (hc : 0<C) (hx : 0<x)
    (ht : t.natAbs=b^3) (heq : ((C:ℤ)-t).natAbs=x^2) (hC : C.factorization 2=0)
    (pairs : Paired a.X) (cols : a.readings (b^3) G) : Measured (b^3) C 2 G a.adjust := by
  by_cases h₀ : (b^3).factorization 2=0
  · exact a.dyadic00 hb hc hx ht heq h₀ hC a.adjust_pos (a.zero_readings Nat.prime_two cols)
  by_cases h₃ : (b^3).factorization 2=3
  · exact a.dyadic30 hb hc ht h₃ hC a.adjust_pos (a.zero_readings Nat.prime_two cols)
  apply a.dyadic_high hb hc ht _ hC pairs cols
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h₀ h₃ ⊢
  omega

end FC.Jet.View
#print axioms FC.Jet.View.dyadic
