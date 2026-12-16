import ThirteenTriBlock
import ThirteenOdd

/-! At 3, every root is charged in its own shifted chart.
The order sum of the four W values is exactly six. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen
open Jet Fibre Refined
variable {K E : Type} [Field K] [Field E] [CharZero K] {t : ℤ}
    {C a b : ℕ} {G : Quad → ℝ}

theorem tri_mean {d : Fin 4 → ℝ} (hh : d 0+d 1+d 2+d 3=6) :
    (∑ i : Quad, idle 3 (1/2+d i.1/3)) = 24*required 3 0 0 := by
  simp [Quad,PairIdx,idle,required,Fintype.sum_prod_type,Fin.sum_univ_succ,ratio.1]
  linarith only [hh]

theorem at_three (rules : Rules) (u : View K E 3 t C) (hb : 0<b) (hc : 0<C) (ha : 0<a)
    (ht : t.natAbs=b^3) (heq : ((C:ℤ)-t).natAbs=a^2) (hC : C.factorization 3=0)
    (pairs : Paired u.X) (cols : Inputs u (b^3) G) :
    Charge u (b^3) G := by
  have s : Scale u.v 0 1 := normal_at u.normal
  have r := rational_law u.j u.normal Nat.prime_three
  let m : ℝ := (b^3).factorization 3
  have hj := ratio_val u.normal (pow_pos hb 3) hc ht
  rw [hC,Nat.cast_zero,sub_zero] at hj
  have hl := signed_quot u.j u.normal Nat.prime_three hc hC hb ht
  have hl' : Log u.j (((t:ℚ)/C:ℚ):K) 0 := by
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast];exact hl
  have hx := signed_quot_value u.normal hc hC ha heq
  rw [← ratio_sub K hc t,Nat.cast_ofNat] at hx
  have hh : (a.factorization 3:ℝ)=0 ∨ 1≤(a.factorization 3:ℝ) := by
    exact_mod_cast (by omega : a.factorization 3=0 ∨ 1≤a.factorization 3)
  have he : Log u.j (1-(((t:ℚ)/C:ℚ):K)) (-1) := by
    rw [← Rat.cast_one,← Rat.cast_sub] at hx ⊢
    exact ratio_log r hx
  have hr := (reg_one u.j le_rfl).sub (reg_ratio u.j u.normal hc hC t) le_rfl
  obtain ⟨d,hd⟩ := u.roots.orders (v:=u.v)
  have H (i k) : TriBlock u.j u.z u.w (u.X i k) m (d i) :=
    tri_block s r u.pair (u.roots.six_fibre i k) hj hl' hx hh he hr
      (by rw [u.roots.six];exact hd i)
  rcases order_ge (k:=3) le_rfl b 3 with h|h
  · have hm : m=0 := by simp only [m,h,Nat.cast_zero]
    have hd' : d 0+d 1+d 2+d 3=6 := by
      have hsum := Poles.product_value u.v (show u.v 9=↑(2*(1:ℝ)) from s.nine)
        (Poles.product_of_factors u.roots.factors) (hd 0) (hd 1) (hd 2) (hd 3)
      linarith only [hsum]
    unfold Charge
    rw [h,hC,← tri_mean hd']
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hd₀,hn,hi⟩ := (H i.1 i.2).1 hm
    exact (cols i).idle rules Nat.prime_three (by decide) u.pair (u.adjust_pos _) hi
      (by linarith) (fun _ => ⟨by linarith,hn⟩)
  have noncentral (i k) (hi : Eqv u.v (u.W i-1) 0) :
      Near u.v u.z u.w (u.X i k) ∧ InChart u.j u.z u.w (u.X i k) (7/6) := by
    rcases (H i k).2 with hh'|h₁
    · rw [u.roots.six] at hh'
      have hu : 3≤m := by unfold m;exact_mod_cast h
      linarith only [hh'.unique hi,hu]
    exact h₁.2
  apply odd_positive u rules Nat.prime_three (by decide) (pow_pos hb _) hc ht hC h pairs cols
  · intro i
    have h₁ := (H i (false,0)).2.imp_right And.left
    rw [u.roots.six] at h₁
    exact h₁
  · exact fun _ i k hi => (noncentral i k hi).1
  exact fun i k hi => (noncentral i k hi).2

end FC.Thirteen
#print axioms FC.Thirteen.at_three
