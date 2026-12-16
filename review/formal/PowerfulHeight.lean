import ATGCovers
import PowerfulValues

/- The comparison law only needs lower bounds on prime orders. All three
   signs are built into Primitive. No low-signature input occurs here. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace FC.Multiplicity
open Refined Fibre Local12 Local12.Plan

variable {A B C a b c i j k n : ℕ}

theorem weaken (h : Orders i B) (hji : j ≤ i) : Orders j B :=
  fun q => (h q).imp_right (fun t => hji.trans t)

theorem lift_orders (h : Orders i b) (le : j≤k*i) : Orders j (b^k) := by
  intro q
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  rcases h q with hz|ht
  · left;rw [hz,mul_zero]
  exact .inr (le.trans (Nat.mul_le_mul_left _ ht))

theorem absent (h : Orders 6 C) : rare C 5=0 := by
  unfold rare
  apply Finset.sum_eq_zero
  intro q _
  have := h q
  exact ite_eq_right (by omega)

theorem bound66_ordered (g : SourcesPQ) (hp : Primitive (a^2) B C)
    (hB : Orders 6 B) (hC : Orders 6 C) (he : C≤B) : Box 56 (a^2) B C := by
  apply loose_high hp he _ (absent hC)
  have hc := weaken hC (by decide : 5≤6)
  unfold LooseF
  rw [show (0.10:ℝ)=0.10000 by norm_num]
  exact read12 (p:=six) hB hc trivial
    (g _ _ _ _ hp hB hc (by simp) trivial (all12 hp he))

theorem bound66 (g : ATG.Principle) (hp : Primitive (a^2) B C)
    (hB : Orders 6 B) (hC : Orders 6 C) : Box 56 (a^2) B C := by
  have s := sourcesPQ g.wide.outer
  rcases le_total C B with he|he
  · exact bound66_ordered s hp hB hC he
  unfold Box
  rw [mxswap]
  exact bound66_ordered s (prim23 hp) hC hB he

theorem data57 (g : SourcesPQ) (hp : Primitive (a^2) B C)
    (hB : Orders 5 B) (hC : Orders 7 C) (ha : All12 B C) :
    Fdata (a^2) B C 0.09274 := by
  have hc := weaken hC (by decide : 5≤7)
  by_cases he : B.factorization 2=5
  · exact read12 (p:=dyadic) hB hc he (g _ _ _ _ hp hB hc (fun _ => hC) he ha)
  exact read12 (p:=five) hB hc he (g _ _ _ _ hp hB hc (fun _ => hC) he ha)

theorem bound57 (g : ATG.Principle) (hp : Primitive (a^2) B C)
    (hB : Orders 5 B) (hC : Orders 7 C) : Box 115 (a^2) B C := by
  have s := sourcesPQ g.wide.outer
  have hr := absent (weaken hC (by decide))
  rcases le_total C B with he|he
  · exact (five_larger hp he (data57 s hp hB hC (all12 hp he)) hr).trans_le
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by decide))
  unfold Box
  rw [mxswap]
  have rev := prim23 hp
  refine loose_seven rev he ?_ ((reverse12 rev).imp_right (data57 s hp hB hC)) hr
  exact read12 (p:=seven) hC hB trivial
    (s _ _ _ _ rev hC hB (by simp) trivial (all12 rev he))

theorem decomposition (hb : 0<b) (h : Orders 2 b) :
    ∃ r s : ℕ, b=r^2*s^3 := by
  let m := fun q => b.factorization q
  let u := fun q => (m q-3*(m q%2))/2
  let v := fun q => m q%2
  refine ⟨∏ q ∈ b.primeFactors,q^u q,∏ q ∈ b.primeFactors,q^v q,?_⟩
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hb.ne']
  rw [← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q _
  rw [← pow_mul,← pow_mul,← pow_add]
  have := h q
  congr 1
  unfold u v m
  omega

theorem mem_values (hb : 0<b) (h : Orders 2 b) (hk : 0<k)
    (bound : b^k<2^n) : b^k ∈ values n k := by
  obtain ⟨r,s,rfl⟩ := decomposition hb h
  have hr : 0<r := by by_contra! e;simp [show r=0 by omega] at hb
  have hs : 0<s := by by_contra! e;simp [show s=0 by omega] at hb
  rw [mul_pow,← pow_mul,← pow_mul] at bound ⊢
  have hh : 0<r^(2*k)*s^(3*k) := by positivity
  have hr' := (Nat.le_mul_of_pos_right (r^(2*k)) (pow_pos hs (3*k))).trans_lt bound
  have hs' := (Nat.le_mul_of_pos_left (s^(3*k)) (pow_pos hr (2*k))).trans_lt bound
  refine List.mem_flatMap.mpr ⟨s,List.mem_filter.mpr
    ⟨List.mem_range.mpr (width_ok (by omega) hs'),decide_eq_true hs⟩,?_⟩
  exact List.mem_filterMap.mpr ⟨r,List.mem_range.mpr (width_ok (by omega) hr'),
    ite_eq_left ⟨hh,bound⟩⟩

end FC.Multiplicity
#print axioms FC.Multiplicity.bound66
#print axioms FC.Multiplicity.bound57
#print axioms FC.Multiplicity.mem_values
