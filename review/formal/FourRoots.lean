import Chart

/-! A factorization, not a prescribed order on the roots, decides which
of the six-point blocks is the exceptional one. The permutation is
local. Repetitions, if any, would count with multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w : K} {a b m : ℝ} {ι : Type}

structure Split4 (u : K) (X : Fin 4 → ι → K) (W : Fin 4 → K) : Prop where
  six : ∀ i t, (X i t)^6 = W i
  factors : ∀ T : K, (T-1)*(9-T)^3-64*u*T^3= -(T-W 0)*(T-W 1)*(T-W 2)*(T-W 3)

variable {X : Fin 4 → ι → K} {W : Fin 4 → K} {u : K}

theorem Split4.fibre (p : Split4 u X W) (i : Fin 4) : Poles.fibre (W i) u := by
  apply sub_eq_zero.mp
  rw [p.factors]
  fin_cases i <;> simp

theorem Split4.six_fibre (p : Split4 u X W) (i : Fin 4) (t : ι) :
    Poles.fibre ((X i t)^6) u := by rw [p.six];exact p.fibre _

theorem one_four (f : Fin 4 → Prop) [DecidablePred f]
    (h : (if f 0 then 1 else 0)+(if f 1 then 1 else 0)+
    (if f 2 then 1 else 0)+(if f 3 then 1 else 0) = (1:ℕ)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, f (σ i) ↔ i=0 := by
  have hc : (Finset.univ.filter f).card = 1 := by
    have ht : (∑ i, if f i then 1 else 0) = (1:ℕ) := by
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc] at h ⊢
      exact h
    simpa only [Finset.sum_boole,Nat.cast_id] using ht
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  refine ⟨Equiv.swap 0 i,fun k => ?_⟩
  have hh : ∀ l, f l ↔ l=i := by
    intro l
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using
      (show l∈Finset.univ.filter f ↔ l∈({i}:Finset (Fin 4)) by rw [hi])
  rw [hh]
  have hg := (Equiv.swap (0:Fin 4) i).injective.eq_iff (a:=k) (b:=0)
  rw [Equiv.swap_apply_left] at hg
  exact hg

variable [CharZero K]

theorem Split4.orders (p : Split4 u X W) : ∃ d : Fin 4 → ℝ, ∀ i, Eqv v (W i) (d i) := by
  have ht (i) : W i≠0 := by
    intro hz
    have h := p.fibre i
    rw [hz] at h
    norm_num [Poles.fibre] at h
  exact Classical.skolem.mp (fun i => finite v (ht i))

theorem group_poles {r : ℚ} (s : Scale v a b) (hr : RationalLaw j)
    (hm : 13≤m) (hp : Eqv v (r:K) (-m)) (p : Split4 (r:K) X W) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i t,
      if i=0 then PoleLarge j (X (σ i) t) a b m else PoleSmall j (X (σ i) t) a b m := by
  obtain ⟨d,h⟩ := p.orders (v:=v)
  have hs := s.sum
  have ha := s.ha
  have hb := s.hb
  have h1 : 6*a<m := by linarith
  have h9 : v 9=↑(2*b) := s.nine
  have h2 : 0≤2*b := by linarith
  have hf (i : Fin 4) : d i=2*b+(m-6*a)/3 ∨ d i= -(m-6*a) :=
    Poles.profile v (p.fibre i) hp (h i) h9 s.c64 h2 h1
  have ht : d 0+d 1+d 2+d 3=3*(2*b) :=
    Poles.product_value v h9 (Poles.product_of_factors p.factors) (h 0) (h 1) (h 2) (h 3)
  obtain ⟨σ,hσ⟩ := one_four (fun i => d i<0)
    (Poles.counts h2 h1 ht (hf 0) (hf 1) (hf 2) (hf 3))
  refine ⟨σ,fun i t => ?_⟩
  have hval : Eqv v ((X (σ i) t)^6) (d (σ i)) := by rw [p.six];exact h _
  rcases pole s hr hm hp (p.six_fibre (σ i) t) with hu|hu
  · have ht' := hval.unique (hu.1.pow 6)
    rw [Nat.cast_ofNat] at ht'
    have hh : i≠0 := mt (hσ i).mpr (by linarith)
    rw [ite_eq_right hh];exact hu
  · have ht' := hval.unique (by simpa only [inv_inv] using hu.1.inv.pow 6 :
      Eqv v ((X (σ i) t)^6) (((6:ℕ):ℝ)*(-((m-6*a)/6))))
    rw [Nat.cast_ofNat] at ht'
    have hh : i=0 := (hσ i).mp (by linarith)
    rw [ite_eq_left hh];exact hu

end FC.Jet
#print axioms FC.Jet.group_poles
