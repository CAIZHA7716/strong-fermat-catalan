import ThirteenPay
import ThirteenShallow

/-! Joint columns with a single short flag when the dyadic order
of B is 0 or 3. Deeper contacts use the ordinary paired charges. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Thirteen
open Jet Fibre Fibre.Test

variable {K E : Type} [Field K] [Field E] [CharZero K]
    {B C x b : ℕ} {t : ℤ} (a : View K E 2 t C) {G : Quad → ℝ}

theorem two_high (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B)
    (hB : B.factorization 2=6 ∨ 9≤B.factorization 2) (hC : C.factorization 2=0)
    (pairs : Paired a.X) (cols : Inputs a B G) : Charge a B G := by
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
  unfold Charge
  rw [hC]
  by_cases he : B.factorization 2=6
  · have hb' : required 2 (B.factorization 2) 0 ≤
        (blend twoPay+3*blend twoPay)/4 := by rw [he];exact two_six_le
    apply permute τ hb'
    intro i
    obtain ⟨hx,hl⟩ := (hτ i).2 trivial
    have hy := flag_other a.j a.normal (by decide) a.pair.canonical.1 (hd _).le hx hl
    rw [show D i.1=2 by unfold D m;rw [he];split <;> norm_num] at hy
    norm_num at hy
    rw [quadPay,ite_self]
    exact (cols (τ i)).readTwo i.2.1 Nat.prime_two (a.adjust_pos _) hy
  apply permute τ (two_high_le (by omega))
  intro i
  obtain ⟨hx,hl⟩ := (hτ i).2 trivial
  have hy := flag_other a.j a.normal (by decide) a.pair.canonical.1 (hd _).le hx hl
  by_cases hi : i.1=0
  · rw [quadPay,ite_eq_left hi]
    have hh : 9≤m := by unfold m;exact_mod_cast hB.resolve_left he
    rw [show D i.1=3+(m-7) by unfold D;rw [ite_eq_left hi];ring] at hy
    exact (cols (τ i)).readRegular i.2.1 (r:=m-7) Nat.prime_two (a.adjust_pos _)
      (by linarith) (Or.inl rfl) hy
  rw [quadPay,ite_eq_right hi]
  rw [show D i.1=2 by unfold D;rw [ite_eq_right hi]] at hy
  norm_num at hy
  exact (cols (τ i)).readTwo i.2.1 Nat.prime_two (a.adjust_pos _) hy

theorem two_zero (rules : Rules) (hb : 0<B) (hc : 0<C) (hx : 0<x)
    (ht : t.natAbs=B) (heq : ((C:ℤ)-t).natAbs=x^2)
    (hB : B.factorization 2=0) (hC : C.factorization 2=0)
    (cols : Inputs a B G) : Charge a B G := by
  have s : Scale a.v 1 0 := normal_at a.normal
  have r := rational_law a.j a.normal Nat.prime_two
  have hj := ratio_val a.normal hb hc ht
  rw [hB,hC,Nat.cast_zero,sub_zero] at hj
  have ha := signed_quot_value a.normal hc hC hx heq
  rw [← ratio_sub K hc t,Nat.cast_ofNat] at ha
  have hl := signed_quot a.j a.normal Nat.prime_two hc hC hx heq
  rw [← ratio_sub K hc t] at hl
  have hm : 1≤(x.factorization 2:ℝ) := by exact_mod_cast odd_difference hb hc hB hC ht hx heq
  apply constant
  intro i
  have hf := a.roots.six_fibre i.1 i.2
  have hd := dyadic_zero s r hf hj ha hm hl
  have hu := ((fibre_unit s hf hj le_rfl).unit_root (by decide)).ge
  have hv := dyadic_centre s hf hj (by norm_num) (by norm_num)
  obtain ⟨y,hy,hv,dt⟩ := short_flag (c:=3/4) s a.pair hu hd
    (by norm_num) (by norm_num) (by norm_num) (hv.ge.down (by norm_num))
  have hr := (cols i).active (r:=3/16) hy (hv.down (by norm_num)) (by norm_num)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  norm_num [required,hB,hC]
  linarith only [rules.two0 hr hv dt,a.adjust_pos i]

theorem two_three (rules : Rules) (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B)
    (hB : B.factorization 2=3) (hC : C.factorization 2=0)
    (cols : Inputs a B G) : Charge a B G := by
  have s : Scale a.v 1 0 := normal_at a.normal
  have r := rational_law a.j a.normal Nat.prime_two
  have hj := ratio_val a.normal hb hc ht
  rw [hB,hC,Nat.cast_zero,Nat.cast_ofNat,sub_zero] at hj
  have hn : (t:ℚ)/C≠0 := by intro h;apply hj.ne;rw [h,Rat.cast_zero]
  apply constant
  intro i
  have hf := a.roots.six_fibre i.1 i.2
  have hd := dyadic_three s r hf hj (r _ hn)
  have hu := ((fibre_unit s hf hj (by norm_num)).unit_root (by decide)).ge
  have hv := dyadic_centre s hf hj (by norm_num) (by norm_num)
  obtain ⟨y,hy,hv,dt⟩ := short_flag (c:=1) s a.pair hu hd
    (by norm_num) (by norm_num) (by norm_num) (hv.ge.down (by norm_num))
  have hr := (cols i).active (r:=1/4) hy (hv.down (by norm_num)) (by norm_num)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  norm_num [required,hB,hC]
  linarith only [rules.two3 hr hv dt,a.adjust_pos i]

theorem at_two (rules : Rules) (hb : 0<b^3) (hc : 0<C) (hx : 0<x)
    (ht : t.natAbs=b^3) (heq : ((C:ℤ)-t).natAbs=x^2) (hC : C.factorization 2=0)
    (pairs : Paired a.X) (cols : Inputs a (b^3) G) : Charge a (b^3) G := by
  by_cases h₀ : (b^3).factorization 2=0
  · exact two_zero a rules hb hc hx ht heq h₀ hC cols
  by_cases h₃ : (b^3).factorization 2=3
  · exact two_three a rules hb hc ht h₃ hC cols
  apply two_high a hb hc ht _ hC pairs cols
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h₀ h₃ ⊢
  omega

end FC.Thirteen
#print axioms FC.Thirteen.at_two
