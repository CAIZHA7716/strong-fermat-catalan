import PowerfulHeight

/- Read both finite checks through the same multiplicity condition.
   This step is a pure implication with the finite computations as premises. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace FC.Multiplicity
open Refined Fibre

variable {a b c k n : ℕ}

/-- One prime occurs to exact order one. -/
def Thin (b : ℕ) := ∃ q : ℕ, q.Prime ∧ b.factorization q=1

theorem thick_of_not_thin (h : ¬Thin b) : Orders 2 b := by
  intro q
  have hn : b.factorization q≠1 := by
    intro he
    have hq : q∈b.primeFactors := Finsupp.mem_support_iff.mpr (show b.factorization q ≠ 0 by omega)
    exact h ⟨q,Nat.prime_of_mem_primeFactors hq,he⟩
  omega

theorem cube_branch (g : ATG.Principle) (ok : cubicCheck=true)
    (hk : 3≤k) (hi : k≤5) (hn : 6≤n) (hp : Primitive (a^2) (b^k) (c^n))
    (h : Orders 2 b) : False := by
  have hB := lift_orders (k:=k) h (by omega : 6≤k*2)
  have bound := bound66 g hp hB (order_ge hn c)
  unfold Box mx at bound
  have hb : 0<b := by by_contra! h0;have := hp.2.1;simp [show b=0 by omega,zero_pow (by omega : k≠0)] at this
  have hm := mem_values (k:=k) (n:=56) hb h (by omega) (by omega)
  have hm' : b^k ∈ cubicValues := by
    simp only [cubicValues,List.mem_append]
    rcases (by omega : k=3 ∨ k=4 ∨ k=5) with rfl|rfl|rfl
    · exact Or.inl (Or.inl hm)
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hm
  have hc := mem_powers (b:=56) (hi:=56) (by decide) hn (Or.inl rfl) hp.2.2.1 (by omega)
  exact pair_ok_sound
    (List.all_eq_true.mp (List.all_eq_true.mp ok _ hm') _ (List.mem_eraseDups.mpr hc)) hp

theorem fifth_branch (g : ATG.Principle) (ok : Fifth.scan fifthValues 20=true)
    (hk : 4≤k) (hu : k≤5) (hp : Primitive (a^2) (b^k) (c^5))
    (h : Orders 2 b) : False := by
  have hB := lift_orders (k:=k) h (by omega : 7≤k*2)
  have bound := bound57 g (prim23 hp) (order_ge le_rfl c) hB
  unfold Box mx at bound
  have hb : 0<b := by by_contra! h0;have := hp.2.1;simp [show b=0 by omega,zero_pow (by omega : k≠0)] at this
  have hm := mem_values (k:=k) (n:=115) hb h (by omega) (by omega)
  have hm' : b^k ∈ fifthValues := by
    simp only [fifthValues,List.mem_append]
    rcases (by omega : k=4 ∨ k=5) with rfl|rfl
    · exact Or.inl hm
    · exact Or.inr hm
  have hc : c < width 115 5 := width_ok (by decide) (by omega)
  exact Fifth.scan_sound (by exact hc) hm' (prim23 hp) ok

theorem read (g : ATG.Principle) (ok : (cubicCheck && Fifth.scan fifthValues 20)=true)
    (hk : 3≤k) (hi : k≤5) (hn : 6≤n ∨ (n=5 ∧ 4≤k ∧ k≤5))
    (hp : Primitive (a^2) (b^k) (c^n)) : Thin b := by
  rw [Bool.and_eq_true] at ok
  by_contra ht
  have h := thick_of_not_thin ht
  rcases hn with hn|⟨rfl,hk',hu⟩
  · exact cube_branch g ok.1 hk hi hn hp h
  · exact fifth_branch g ok.2 hk' hu hp h

end FC.Multiplicity
#print axioms FC.Multiplicity.read
