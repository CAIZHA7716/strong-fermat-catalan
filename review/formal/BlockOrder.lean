import FourRoots
import DyadicHigh

/-! Count a distinguished block by one product identity. The test is
independent of the absolute size and of the sign of the two depths. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FC.Jet

theorem split_distinct {d : Fin 4 → ℝ} {a b : ℝ} (hne : a≠b)
    (h : ∀ i, d i=a ∨ d i=b) (ht : d 0+d 1+d 2+d 3=a+3*b) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, d (σ i) = if i=0 then a else b := by
  have step (i) : d i = b+(if d i=a then (1:ℝ) else 0)*(a-b) := by
    rcases h i with hi|hi
    · rw [hi,ite_eq_left rfl];ring
    · rw [hi,ite_eq_right (Ne.symm hne)];ring
  let f := fun i => if d i=a then (1:ℕ) else 0
  have hr (i) : (f i:ℝ)*(a-b)=d i-b := by
    unfold f
    rw [Nat.cast_ite,Nat.cast_zero,Nat.cast_one];linarith only [step i]
  have hu : (f 0:ℝ)+f 1+f 2+f 3=1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [add_mul,add_mul,add_mul,hr,hr,hr,hr,one_mul]
    linarith
  have hu' : f 0+f 1+f 2+f 3=1 := by exact_mod_cast hu
  obtain ⟨σ,hσ⟩ := one_four (fun i => d i=a) hu'
  refine ⟨σ,fun i => ?_⟩
  split
  · exact (hσ i).mpr (by assumption)
  · exact (h _).resolve_left (mt (hσ i).mp (by assumption))

theorem split_four {d : Fin 4 → ℝ} {a b : ℝ} (h : ∀ i, d i=a ∨ d i=b)
    (ht : d 0+d 1+d 2+d 3=a+3*b) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, d (σ i) = if i=0 then a else b := by
  by_cases he : a=b
  · subst a;refine ⟨Equiv.refl _,fun i => ?_⟩;simpa using h i
  exact split_distinct he h ht

variable {K : Type} [Field K] {v : Val K} {a b m : ℝ} {ι : Type}
    {X : Fin 4 → ι → K} {W : Fin 4 → K} {J : K}

theorem Split4.product_one (p : Split4 J X W) :
    (W 0-1)*(W 1-1)*(W 2-1)*(W 3-1)=64*J := by
  linear_combination p.factors 1

theorem prod4_val {x y z t : K} {a b c d m : ℝ} (h : Eqv v (x*y*z*t) m)
    (hx : Eqv v x a) (hy : Eqv v y b) (hz : Eqv v z c) (ht : Eqv v t d) :
    a+b+c+d=m := (((hx.mul hy).mul hz).mul ht).unique h

theorem Split4.group_one (p : Split4 J X W) (s : Scale v a b)
    (hj : Eqv v J m) {r u : ℝ} (ht : r+3*u=6*a+m)
    (h : ∀ i, Eqv v (W i-1) r ∨ Eqv v (W i-1) u) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, Eqv v (W (σ i)-1) (if i=0 then r else u) := by
  have he (i) : W i-1≠0 := (h i).elim Eqv.ne Eqv.ne
  choose d hd using fun i => finite v (he i)
  have h₁ : ∀ i, d i=r ∨ d i=u := fun i =>
    (h i).imp (hd i).unique (hd i).unique
  have hv := s.c64.mul hj
  rw [← p.product_one] at hv
  have ht' := (prod4_val hv (hd 0) (hd 1) (hd 2) (hd 3)).trans ht.symm
  obtain ⟨σ,hσ⟩ := split_four h₁ ht'
  exact ⟨σ,fun i => (hd _).shift (hσ i)⟩

theorem Split4.dyadic (p : Split4 J X W) (s : Scale v 1 0) (hj : Eqv v J m)
    (hm : m=6 ∨ 9≤m) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, Eqv v (W (σ i)-1) (if i=0 then m-3 else 3) := by
  apply p.group_one s hj (by linarith)
  intro i
  obtain ⟨d,_,hd,_,h,_⟩ := deep_two_orders s (p.fibre i) hj hm
  exact h.symm.imp hd.shift hd.shift

end FC.Jet
#print axioms FC.Jet.split_four
#print axioms FC.Jet.Split4.dyadic
