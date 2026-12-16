import Dual24LocalPoles

/-! The reciprocal 24-point estimate only needs the two tame cases once
the last base is prime to 6. This file uses the same contraction argument
on the range 10 ≤ m, leaving the estimates at 2 and 3 unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FC.Dual24Local.Tame
open Jet
variable {K E : Type} [Field K] [Field E] [CharZero K]
    {v : Val K} {j : Lift v E} {x z w U T : K} {q : ℕ} {m : ℝ} {u : ℚ}

theorem pole_square {u : ℚ} (s : Scale v 0 0) (r : RationalLaw j) (hm : 10≤m)
    (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (x^2) (u:K)) :
    PoleSmall j x (0:ℝ) (0:ℝ) m ∨ PoleLarge j x (0:ℝ) m := by
  have hu : u≠0 := by intro h;apply hp.ne;rw [h,Rat.cast_zero]
  have hx := square_ne hf
  obtain ⟨d,hd⟩ := finite v hx
  have hw := hd.pow 2
  rw [Nat.cast_ofNat] at hw
  have ha := s.ha
  have hb := s.hb
  have hs := s.sum
  have h := Poles.profile v hf (show v (u:K)=↑(-m) from hp)
    (show v (x^2)=↑(2*d) from hw) (show v 9=↑(2*(0:ℝ)) from s.nine) (show v 64=↑(6*(0:ℝ)) from s.c64)
    (by linarith) (by linarith)
  rcases h with h|h
  · left
    have h₁ : d=(2*(0:ℝ)+(m-6*(0:ℝ))/3)/2 := by linarith
    obtain ⟨hr,hr'⟩ := rational_small r hu
    refine ⟨h₁ ▸ hd,quadratic_contraction hx (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hp.ne))
      (by norm_num : (1:K)/9≠0) s.six (by linarith) hr hr' ?_ ?_ (square_small hp.ne hf)⟩
    · exact hw.ge.down (by linarith)
    · exact (hw.mul ((val_one v).div s.nine)).ge.down (by linarith)
  · right
    have h₁ : -d=(m-6*(0:ℝ))/2 := by linarith
    obtain ⟨hr,hr'⟩ := rational_large r hu
    have hv := hd.inv.pow 2
    rw [Nat.cast_ofNat] at hv
    refine ⟨h₁ ▸ hd.inv,quadratic_contraction (inv_ne_zero hx)
      (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hp.ne))
      (by norm_num : (9:K)≠0) (show Eqv v ((2:ℕ):K) (0:ℝ) by simpa using s.two) (by linarith) hr hr' ?_ ?_ (square_large hx hp.ne hf)⟩
    · exact hv.ge.down (by linarith)
    · exact (hv.mul s.nine).ge.down (by linarith)

theorem pole_shift {u : ℚ} (s : Scale v 0 0) (r : RationalLaw j) (hm : 10≤m)
    (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (T^2) (u:K)) (hX : U^3*(T+1)=T-1) :
    (Eqv v (T^2) (2*(0:ℝ)+(m-6*(0:ℝ))/3) ∧ Eqv v (U^3-eps true) ((0:ℝ)+m/6) ∧
      Log j (U^3-eps true) (-(1+(0:ℝ)+(0:ℝ)))) ∨
    (Eqv v (T^2) (6*(0:ℝ)-m) ∧ Eqv v (U^3-eps false) (m/2-2*(0:ℝ)) ∧
      Log j (U^3-eps false) (-(1+(0:ℝ)+(0:ℝ)))) := by
  have ha := s.ha
  have hb := s.hb
  have hs := s.sum
  have hk : 1≤1+(0:ℝ)+(0:ℝ) := by linarith
  rcases pole_square s r hm hp hf with ⟨hy,hl⟩|⟨hy,hl⟩
  · have hd : 0<(2*(0:ℝ)+(m-6*(0:ℝ))/3)/2 := by linarith
    have he : U^3-eps true=2*T/(1+T) := by
      apply (eq_div_iff ((val_one v).add_ge hy.ge hd).ne).mpr
      simp only [eps,ite_true]
      linear_combination hX
    have hc : Log j 2 (-1) := by simpa using r 2 (by norm_num)
    obtain ⟨hv,hw⟩ := perturb hk hy hd (hl.down (by linarith)) s.two hc he
    exact Or.inl ⟨(hy.pow 2).shift (by norm_num;ring),hv.shift (by ring),hw⟩
  · have hd : 0<(m-6*(0:ℝ))/2 := by linarith
    have he : U^3-eps false=(-2)*T⁻¹/(1+T⁻¹) := by
      apply (eq_div_iff ((val_one v).add_ge hy.ge hd).ne).mpr
      simp only [eps,Bool.false_eq_true,ite_false]
      have ht := square_ne hf
      field_simp
      linear_combination hX
    have hc : Log j (-2) (-1) := by simpa using r (-2) (by norm_num)
    obtain ⟨hv,hw⟩ := perturb hk hy hd (hl.down (by linarith)) s.two.neg hc he
    have ht := hy.inv
    rw [inv_inv] at ht
    exact Or.inr ⟨(ht.pow 2).shift (by norm_num;ring),hv.shift (by ring),hw⟩

theorem pole_other {u : ℚ} {q : ℕ} (j : Lift v E) (hv : Normal v q) (hq : q.Prime)
    (h₂ : q≠2) (h₃ : q≠3) (hz : z^2+z+1=0)
    (hm : 10≤m) (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (T^2) (u:K))
    (hX : U^3*(T+1)=T-1) :
    (Eqv v (T^2) (m/3) ∧ Located j z U true (m/6) (m/6-1)) ∨
    (Eqv v (T^2) (-m) ∧ Located j z U false (m/2) (m/2-1)) := by
  have s : Scale v 0 0 := by simpa [At,h₂,h₃] using normal_at hv
  have hh := pole_shift s (rational_law j hv hq) hm hp hf hX
  norm_num at hh
  rcases hh with ⟨ht,hx,hl⟩|⟨ht,hx,hl⟩
  · exact Or.inl ⟨ht,flag_other_at j hv h₃ hz (k:=1) le_rfl (by linarith) hx hl⟩
  exact Or.inr ⟨ht,flag_other_at j hv h₃ hz (k:=1) le_rfl (by linarith) hx hl⟩

theorem pole_case (j : Lift v E) (hv : Normal v q) (p : Eisen z w) (hq : q.Prime)
    (h₂ : q≠2) (h₃ : q≠3)
    (hm : 10≤m) (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (T^2) (u:K))
    (hX : U^3*(T+1)=T-1) {d : ℝ} (hd : Eqv v (T^2) d) :
    (0<d ∧ PoleChart j z w U q true m) ∨ (d<0 ∧ PoleChart j z w U q false m) := by
  have h₀ := extra_nonneg (normal_at hv) p U
  rcases pole_other j hv hq h₂ h₃ p.canonical.1 hm hp hf hX with ⟨ht,h⟩|⟨ht,h⟩
  · refine Or.inl ⟨by linarith only [ht.unique hd,hm],?_⟩
    simpa [PoleChart,depth,cost,credit,h₂,h₃] using And.intro h h₀
  refine Or.inr ⟨by linarith only [ht.unique hd,hm],?_⟩
  simpa [PoleChart,depth,cost,credit,h₂,h₃] using And.intro h h₀

variable {ι : Type} {W : Fin 4 → K} {X Y : Fin 4 → ι → K}

theorem pole_blocks (j : Lift v E) (hv : Normal v q) (p : Eisen z w) (hq : q.Prime)
    (h₂ : q≠2) (h₃ : q≠3)
    (hm : 10≤m) (hp : Eqv v (u:K) (-m)) (f : Quartic (u:K) W)
    (ht : ∀ i k, (Y i k)^2=W i) (hX : ∀ i k, (X i k)^3*(Y i k+1)=Y i k-1) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i k,
      PoleChart j z w (X (σ i) k) q (decide (i≠0)) m := by
  have hf (i : Fin 4) : W i≠0 := by
    intro e
    have h := f.fibre i
    rw [e] at h
    norm_num [Poles.fibre] at h
  choose d hd using fun i => finite v (hf i)
  have s := normal_at hv
  unfold At at s
  let a : ℝ := if q=2 then 1 else 0
  let b : ℝ := if q=3 then 1 else 0
  have h₁ : 6*a<m := by unfold a;split <;> linarith
  have h₉ : v 9=↑(2*b) := s.nine
  have hb' : 0≤2*b := by unfold b;split <;> norm_num
  have h (i : Fin 4) : d i=2*b+(m-6*a)/3 ∨ d i= -(m-6*a) :=
    Poles.profile v (f.fibre i) hp (hd i) h₉ s.c64 hb' h₁
  have hu : d 0+d 1+d 2+d 3=3*(2*b) :=
    Poles.product_value v h₉ (Poles.product_of_factors f) (hd 0) (hd 1) (hd 2) (hd 3)
  obtain ⟨σ,hσ⟩ := one_four (fun i => d i<0)
    (Poles.counts hb' h₁ hu (h 0) (h 1) (h 2) (h 3))
  refine ⟨σ,fun i k => ?_⟩
  have he : Poles.fibre ((Y (σ i) k)^2) (u:K) := by rw [ht];exact f.fibre _
  have hy : Eqv v ((Y (σ i) k)^2) (d (σ i)) := by rw [ht];exact hd _
  rcases pole_case j hv p hq h₂ h₃ hm hp he (hX _ _) hy with ⟨h₀,hr⟩|⟨h₀,hr⟩
  · have hi : i≠0 := mt (hσ i).mpr (not_lt.mpr h₀.le)
    simpa only [decide_eq_true hi] using hr
  have hi := (hσ i).mp h₀
  subst i
  exact hr

theorem at_poles {B C : ℕ} {t : ℤ} (j : Lift v E) (hv : Normal v q)
    (h₂ : q≠2) (h₃ : q≠3)
    (p : Eisen z w) (hq : q.Prime) (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B)
    (hg : B.gcd C=1) (hm : 10≤C.factorization q)
    (f : Quartic (((t:ℚ)/C:ℚ):K) W) (hy : ∀ i k, (Y i k)^2=W i)
    (hX : ∀ i k, (X i k)^3*(Y i k+1)=Y i k-1) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i k,
      PoleChart j z w (X (σ i) k) q (decide (i≠0)) (C.factorization q) := by
  have hz := other_zero hq hg (show C.factorization q≠0 by omega)
  have hp := ratio_val hv hb hc ht
  rw [hz,Nat.cast_zero,zero_sub] at hp
  exact pole_blocks j hv p hq h₂ h₃ (by exact_mod_cast hm) hp f hy hX

end FC.Dual24Local.Tame
#print axioms FC.Dual24Local.Tame.at_poles
