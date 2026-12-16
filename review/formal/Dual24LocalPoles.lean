import Dual24LocalContact
import RowHeight

/-! Contact and row-content bounds in the two positive-weight charts.
The sign of the order of W determines the branch, hence the same
branch works for all six points of each block. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Dual24Local
open Jet
variable {K E : Type} [Field K] [Field E] [CharZero K]
    {v : Val K} {j : Lift v E} {z w U T : K} {q : ℕ} {m : ℝ} {u : ℚ}

def depth (q : ℕ) (l : Bool) (m : ℝ) :=
  if l then (if q=3 then m/6+1/2 else m/6)
  else (if q=2 then m/2-2 else if q=3 then m/2-3/2 else m/2)

def cost (q : ℕ) : ℝ := if q=2 ∨ q=3 then 2 else 1

def credit (q : ℕ) (l : Bool) : ℝ := if q=3 ∧ l=false then 1/2 else 0

def PoleChart (j : Lift v E) (z w U : K) (q : ℕ) (l : Bool) (m : ℝ) : Prop :=
  Located j z U l (depth q l m) (depth q l m-cost q) ∧ credit q l≤extra v z w U

theorem pole_three_credit (j : Lift v E) (hv : Normal v 3) (p : Eisen z w)
    (hm : 13≤m) (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (T^2) (u:K))
    (hX : U^3*(T+1)=T-1) (hd : Eqv v (T^2) (-m)) :
    1/2≤extra v z w U := by
  have s : Scale v 0 1 := normal_at hv
  have hh := pole_shift s (rational_law j hv Nat.prime_three) hm hp hf hX
  norm_num at hh
  rcases hh with ⟨ht,_,_⟩|⟨_,hx,_⟩
  · linarith only [ht.unique hd,hm]
  rw [p.canonical.2]
  exact short_extra s p.canonical.1 (d:=m/2) (by linarith) hx

theorem pole_case (j : Lift v E) (hv : Normal v q) (p : Eisen z w) (hq : q.Prime)
    (hm : 13≤m) (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (T^2) (u:K))
    (hX : U^3*(T+1)=T-1) {d : ℝ} (hd : Eqv v (T^2) d) :
    (0<d ∧ PoleChart j z w U q true m) ∨ (d<0 ∧ PoleChart j z w U q false m) := by
  have h₀ := extra_nonneg (normal_at hv) p U
  by_cases h₂ : q=2
  · subst q
    rcases pole_two j hv p.canonical.1 hm hp hf hX with ⟨ht,h⟩|⟨ht,h⟩
    · exact Or.inl ⟨by linarith only [ht.unique hd,hm],h,h₀⟩
    exact Or.inr ⟨by linarith only [ht.unique hd,hm],h,h₀⟩
  by_cases h₃ : q=3
  · subst q
    rcases pole_three j hv p.canonical.1 hm hp hf hX with ⟨ht,h⟩|⟨ht,h⟩
    · exact Or.inl ⟨by linarith only [ht.unique hd,hm],h,h₀⟩
    exact Or.inr ⟨by linarith only [ht.unique hd,hm],h,pole_three_credit j hv p hm hp hf hX ht⟩
  rcases pole_other j hv hq h₂ h₃ p.canonical.1 hm hp hf hX with ⟨ht,h⟩|⟨ht,h⟩
  · refine Or.inl ⟨by linarith only [ht.unique hd,hm],?_⟩
    simpa [PoleChart,depth,cost,credit,h₂,h₃] using And.intro h h₀
  refine Or.inr ⟨by linarith only [ht.unique hd,hm],?_⟩
  simpa [PoleChart,depth,cost,credit,h₂,h₃] using And.intro h h₀

variable {ι : Type} {W : Fin 4 → K} {X Y : Fin 4 → ι → K}

def Quartic (u : K) (W : Fin 4 → K) : Prop :=
  ∀ x : K, (x-1)*(9-x)^3-64*u*x^3= -(x-W 0)*(x-W 1)*(x-W 2)*(x-W 3)

omit [CharZero K] in
theorem Quartic.fibre {r : K} (p : Quartic r W) (i : Fin 4) :
    Poles.fibre (W i) r := by
  apply sub_eq_zero.mp
  rw [p]
  fin_cases i <;> simp

theorem pole_blocks (j : Lift v E) (hv : Normal v q) (p : Eisen z w) (hq : q.Prime)
    (hm : 13≤m) (hp : Eqv v (u:K) (-m)) (f : Quartic (u:K) W)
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
  have h₂ : 0≤2*b := by unfold b;split <;> norm_num
  have h (i : Fin 4) : d i=2*b+(m-6*a)/3 ∨ d i= -(m-6*a) :=
    Poles.profile v (f.fibre i) hp (hd i) h₉ s.c64 h₂ h₁
  have hu : d 0+d 1+d 2+d 3=3*(2*b) :=
    Poles.product_value v h₉ (Poles.product_of_factors f) (hd 0) (hd 1) (hd 2) (hd 3)
  obtain ⟨σ,hσ⟩ := one_four (fun i => d i<0)
    (Poles.counts h₂ h₁ hu (h 0) (h 1) (h 2) (h 3))
  refine ⟨σ,fun i k => ?_⟩
  have he : Poles.fibre ((Y (σ i) k)^2) (u:K) := by rw [ht];exact f.fibre _
  have hy : Eqv v ((Y (σ i) k)^2) (d (σ i)) := by rw [ht];exact hd _
  rcases pole_case j hv p hq hm hp he (hX _ _) hy with ⟨h₀,hr⟩|⟨h₀,hr⟩
  · have hi : i≠0 := mt (hσ i).mpr (not_lt.mpr h₀.le)
    simpa only [decide_eq_true hi] using hr
  have hi := (hσ i).mp h₀
  subst i
  exact hr

theorem at_poles {B C : ℕ} {t : ℤ} (j : Lift v E) (hv : Normal v q)
    (p : Eisen z w) (hq : q.Prime) (hb : 0<B) (hc : 0<C) (ht : t.natAbs=B)
    (hg : B.gcd C=1) (hm : 13≤C.factorization q)
    (f : Quartic (((t:ℚ)/C:ℚ):K) W) (hy : ∀ i k, (Y i k)^2=W i)
    (hX : ∀ i k, (X i k)^3*(Y i k+1)=Y i k-1) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i k,
      PoleChart j z w (X (σ i) k) q (decide (i≠0)) (C.factorization q) := by
  have hz := other_zero hq hg (show C.factorization q≠0 by omega)
  have hp := ratio_val hv hb hc ht
  rw [hz,Nat.cast_zero,zero_sub] at hp
  exact pole_blocks j hv p hq (by exact_mod_cast hm) hp f hy hX

end FC.Dual24Local
#print axioms FC.Dual24Local.pole_case
#print axioms FC.Dual24Local.at_poles
