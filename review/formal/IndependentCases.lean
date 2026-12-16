import FromFibres

/-! A dependency split, isolating what the application proves without
a global classification. The inputs are implications for marked fibers,
not formal constructions of the underlying geometric theory. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace FC.Cases
open Refined

theorem high (s : Fibre.OuterPQ) {p q : ℕ} (hp : 5≤p) (hq : 7≤q) :
    Excludes 2 p q := by
  have h := from_loose (geometryPQ (Fibre.sourcesPQ s))
  rcases hp.eq_or_lt with h5|h6
  · subst p;exact h.fiveHigh q hq
  · exact h.high p q h6 (by omega)

theorem all_mixed (s : Fibre.OuterPQ) (t : Sources46) {p q : ℕ}
    (hp : 4≤p) (hq : 6≤q) : Excludes 2 p q := by
  rcases hp.eq_or_lt with h4|h5
  · subst p;exact Uniform.four_all (geometry46 t) q hq
  rcases hq.eq_or_lt with h6|h7
  · subst q
    by_cases h : p=5
    · subst p;exact Uniform.five_six (geometry46 t)
    exact (from_loose (geometryPQ (Fibre.sourcesPQ s))).high p 6 (by omega) le_rfl
  exact high s h5 h7

theorem sharp (s : Fibre.Outer23) {a b c n : ℕ}
    (hn : 17≤n) (hp : Primitive (a^2) (b^3) (c^n)) :
    max (b^3) (c^n) < 2^(if n=17 then 258 else 221 : ℕ) ∧
    mx (a^2) (b^3) (c^n) < 2^(if n=17 then 259 else 222 : ℕ) := by
  obtain ⟨h₁,h₂⟩ := precise (Fibre.sources23 s) hn hp
  refine ⟨h₁,?_⟩
  have he : bits n+1=(if n=17 then 259 else 222) := by unfold bits;split <;> decide
  rw [← he];exact h₂

theorem prime (s : Fibre.Outer23) (f : Trace.FNS) {n a b c : ℕ}
    (hn : 17≤n) (pr : n.Prime) (hc : 2≤c) :
    ¬ Primitive (a^2) (b^3) (c^n) := by
  intro hp
  have pr' := (prime_iff n).mpr pr
  have box := height23 hn hp (geometry23 (Fibre.sources23 s) n a b c hn hp)
  obtain ⟨hz,hy⟩ := range23 hn pr' hp box
  apply trace_of_fns f n a b c hn (cap_prime hc box) pr' hc hz hy _ hp
  unfold Box mx at box
  omega

theorem twentyFive (s : Fibre.Outer23) (ed : Forms.EdwardsProjection)
    {a b c : ℕ} (hc : 2≤c) : ¬ Primitive (a^2) (b^3) (c^25) := by
  intro hp
  have hn : 17≤25 := by decide
  have box := height23 hn hp (geometry23 (Fibre.sources23 s) 25 a b c hn hp)
  obtain ⟨hb,hc5,hc'⟩ := Forms.descent box
  obtain ⟨G,H,u,v,hmem,hg,hh⟩ := ed a b c hp
  have hrow : (Forms.both G H && Forms.inspect G H)=true :=
    List.all_eq_true.mp Forms.all_models_checked (G,H) hmem
  rw [Bool.and_eq_true] at hrow
  obtain ⟨hu,hv⟩ := Forms.small (u:=u) (v:=v) (G:=G) (H:=H)
    (by rw [hg];exact hb) (by rw [hh];exact hc5) hrow.1
  exact Forms.reject_sound hc hc' hg hh hp.2.2.2.2.2.1
    (List.all_eq_true.mp (List.all_eq_true.mp hrow.2 u (Forms.grid_mem hu)) v (Forms.grid_mem hv))

theorem has_factor (s : Fibre.Outer23) (ed : Forms.EdwardsProjection) (f : Trace.FNS)
    {a b c n : ℕ} (hc : 2≤c) (hn : 0<n)
    (h : 25 ∣ n ∨ ∃ p, p.Prime ∧ 17≤p ∧ p∣n) :
    ¬ Primitive (a^2) (b^3) (c^n) := by
  rintro hp
  have pow_two (k : ℕ) (hk : 1≤k) : 2≤c^k := by
    have hlt := Nat.pow_le_pow_right (by omega : 0<c) hk
    rw [pow_one] at hlt
    exact hc.trans hlt
  rcases h with ⟨k,hk⟩|⟨p,pr,hl,k,hk⟩
  · have hk' : 1≤k := by omega
    rw [hk,Nat.mul_comm 25 k,pow_mul] at hp
    exact twentyFive s ed (pow_two k hk') hp
  · have hk' : 1≤k := by by_contra! he;rw [show k=0 by omega,mul_zero] at hk;omega
    rw [hk,Nat.mul_comm p k,pow_mul] at hp
    exact prime s f hl pr (pow_two k hk') hp

end FC.Cases
#check FC.Cases.high
#check FC.Cases.all_mixed
#check FC.Cases.sharp
#check FC.Cases.prime
#check FC.Cases.twentyFive
#print axioms FC.Cases.high
#print axioms FC.Cases.all_mixed
#print axioms FC.Cases.sharp
#print axioms FC.Cases.has_factor
