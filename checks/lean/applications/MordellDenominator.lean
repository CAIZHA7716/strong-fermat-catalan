import TailRoute
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
Integer consequences of the two spectral estimates for Mordell
denominators. SixLoss is an explicit hypothesis from the paper.
All comparisons in this file are between integers, including the
exponent bound. The coefficient divisor and the support products
are computed from D and Z.
-/
set_option autoImplicit false
set_option exponentiation.threshold 5000
namespace SFC12.Denom

def Outside (k R n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ R → p ∣ n → p^k ∣ n

def SixLoss : Prop :=
  ∀ A B C R U : ℕ, FC.Primitive A B C → 0 < R → 0 < U →
    Outside 2 R A → Outside 3 R B → Outside 6 R C → Outside 12 (R*U) C →
      max A (max B C) < 2^2230 * R^106 * U^25 ∧ C^2 < 2^4460 * R^210 * U^45

def Missing (D Z R : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ D → ¬ p ∣ Z → p ∣ R

def Singles (Z U : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ Z → ¬ p^2 ∣ Z → p ∣ U

def missed (D Z : ℕ) := ∏ p ∈ D.primeFactors with 5 ≤ p ∧ ¬ p ∣ Z, p
def singles (Z : ℕ) := ∏ p ∈ Z.primeFactors with 5 ≤ p ∧ ¬ p^2 ∣ Z, p
def radical (D : ℕ) := ∏ p ∈ D.primeFactors, p

theorem product_pos (n : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    0 < ∏ p ∈ n.primeFactors with f p, p :=
  Finset.prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos)

theorem missed_ok (D Z : ℕ) (hd : 0 < D) : Missing D Z (missed D Z) := by
  intro p hp h5 hpd hn
  exact Finset.dvd_prod_of_mem (fun p : ℕ => p)
    (Finset.mem_filter.mpr ⟨hp.mem_primeFactors hpd hd.ne',h5,hn⟩)

theorem singles_ok (Z : ℕ) (hz : 0 < Z) : Singles Z (singles Z) := by
  intro p hp h5 hpz hn
  exact Finset.dvd_prod_of_mem (fun p : ℕ => p)
    (Finset.mem_filter.mpr ⟨hp.mem_primeFactors hpz hz.ne',h5,hn⟩)

abbrev Relation (a b c : ℕ) := a+b=c ∨ a+c=b ∨ b+c=a

theorem signed_relation {D X Y : ℤ} {Z : ℕ}
    (eq : Y^2 = X^3 + D*(Z:ℤ)^6) :
    Relation (Y.natAbs^2) (X.natAbs^3) (D.natAbs*Z^6) := by
  have aux (a b c : ℤ) (e : a = b+c) : Relation a.natAbs b.natAbs c.natAbs := by
    unfold Relation
    omega
  have h := aux _ _ _ eq
  simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using h

theorem divides_third {a b c q : ℕ} (he : Relation a b c)
    (ha : q ∣ a) (hb : q ∣ b) : q ∣ c := by
  rcases he with e|e|e
  · exact e ▸ dvd_add ha hb
  · exact (Nat.dvd_add_iff_right ha).mpr (e.symm ▸ hb)
  · exact (Nat.dvd_add_iff_right hb).mpr (e.symm ▸ ha)

theorem primitive {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : a.gcd b = 1) (e : Relation a b c) : FC.Primitive a b c := by
  refine ⟨ha,hb,hc,h,?_,?_,e⟩
  · apply Nat.eq_one_of_dvd_one
    rw [← h]
    have hu : Relation a c b := by unfold Relation at *; omega
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (divides_third hu (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  · apply Nat.eq_one_of_dvd_one
    rw [← h]
    have hu : Relation b c a := by unfold Relation at *; omega
    exact Nat.dvd_gcd
      (divides_third hu (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_left _ _)

theorem shrink {a b c g A B C : ℕ} (he : Relation a b c)
    (ha : a = g*A) (hb : b = g*B) (hc : c = g*C) (hg : 0 < g) : Relation A B C := by
  rw [ha,hb,hc] at he
  rcases he with e|e|e
  · exact Or.inl (Nat.mul_left_cancel hg ((Nat.mul_add _ _ _).trans e))
  · exact Or.inr (Or.inl (Nat.mul_left_cancel hg ((Nat.mul_add _ _ _).trans e)))
  · exact Or.inr (Or.inr (Nat.mul_left_cancel hg ((Nat.mul_add _ _ _).trans e)))

theorem outside_divisor {D Z R g : ℕ} (h : Missing D Z R) (hd : g ∣ D)
    (hgz : Nat.Coprime g Z) (p : ℕ) (pr : p.Prime) (h5 : 5 ≤ p) (hpr : ¬ p ∣ R) :
    Nat.Coprime p g := by
  apply pr.coprime_iff_not_dvd.mpr
  intro hpg
  exact hpr (h p pr h5 (hpg.trans hd)
    (fun hpz => pr.not_dvd_one (hgz.gcd_eq_one ▸ Nat.dvd_gcd hpg hpz)))

theorem outside_power {D Z R g n k t : ℕ} (h : Missing D Z R) (hd : g ∣ D)
    (hgz : Nat.Coprime g Z) (e : t^k = g*n) : Outside k R n := by
  intro p pr h5 hpr hpn
  have d : p ∣ t^k := e.symm ▸ dvd_mul_of_dvd_right hpn _
  have d' := pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow d) k
  rw [e] at d'
  exact ((outside_divisor h hd hgz p pr h5 hpr).pow_left k).dvd_of_dvd_mul_left d'

theorem reduce (loss : SixLoss) {X Y D Z R U : ℕ} (hx : 0<X) (hy : 0<Y)
    (hd : 0<D) (hz : 0<Z) (hXZ : Nat.Coprime X Z)
    (he : Relation (Y^2) (X^3) (D*Z^6))
    (hR : 0<R) (hU : 0<U) (hm : Missing D Z R) (hu : Singles Z U) :
    X^3 < Nat.gcd (Y^2) (X^3) * (2^2230 * R^106 * U^25) ∧
      Z^12 < 2^4460 * R^210 * U^45 := by
  let g := Nat.gcd (Y^2) (X^3)
  have gy : g ∣ Y^2 := Nat.gcd_dvd_left _ _
  have gx : g ∣ X^3 := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
  have gZ : Nat.Coprime g Z := Nat.Coprime.of_dvd_left gx (hXZ.pow_left 3)
  have gd : g ∣ D := (gZ.pow_right 6).dvd_of_dvd_mul_right (divides_third he gy gx)
  obtain ⟨A,hA⟩ := gy
  obtain ⟨B,hB⟩ := gx
  obtain ⟨d,hD⟩ := gd
  have hd' : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [e] at hD; omega)
  let C := d*Z^6
  have hC : D*Z^6 = g*C := by rw [hD, Nat.mul_assoc]
  have hr := shrink he hA hB hC hg
  have hc : A.gcd B = 1 := by
    have e : Nat.gcd (g*A) (g*B) = g := by rw [← hA,← hB]
    rw [Nat.gcd_mul_left] at e
    exact Nat.mul_left_cancel hg (e.trans (Nat.mul_one _).symm)
  have hAp : 0<A := Nat.pos_of_ne_zero (fun e => by simp [e,hy.ne'] at hA)
  have hBp : 0<B := Nat.pos_of_ne_zero (fun e => by simp [e,hx.ne'] at hB)
  have prim := primitive hAp hBp (show 0<C by unfold C; positivity) hc hr
  have divZ (p : ℕ) (pr : p.Prime) (h5 : 5 ≤ p) (hpr : ¬ p ∣ R) (hpc : p ∣ C) : p ∣ Z := by
    rcases pr.dvd_mul.mp hpc with hp|hp
    · by_contra hn
      exact hpr (hm p pr h5 (hp.trans (show d ∣ D from ⟨g,by rw [hD,mul_comm]⟩)) hn)
    · exact pr.dvd_of_dvd_pow hp
  have o6 : Outside 6 R C := by
    intro p pr h5 hpr hpc
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (divZ p pr h5 hpr hpc) 6) _
  have o12 : Outside 12 (R*U) C := by
    intro p pr h5 hpru hpc
    have hpz := divZ p pr h5 (fun h => hpru (dvd_mul_of_dvd_left h _)) hpc
    have hp2 : p^2 ∣ Z := by
      by_contra hn
      exact hpru (dvd_mul_of_dvd_right (hu p pr h5 hpz hn) _)
    have d12 := pow_dvd_pow_of_dvd hp2 6
    rw [← pow_mul] at d12
    exact dvd_mul_of_dvd_right d12 _
  obtain ⟨b1,b2⟩ := loss A B C R U prim hR hU
    (outside_power hm ⟨d,hD⟩ gZ hA) (outside_power hm ⟨d,hD⟩ gZ hB) o6 o12
  have hlt := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) b1
  have hres := Nat.mul_lt_mul_of_pos_left hlt hg
  rw [← hB] at hres
  refine ⟨hres,?_⟩
  have hlow : Z^6 ≤ C := Nat.le_mul_of_pos_left _ hd'
  have hh := (Nat.pow_le_pow_left hlow 2).trans_lt b2
  rw [← pow_mul] at hh
  exact hh


theorem bound_nat (loss : SixLoss) {X Y D Z R U : ℕ}
    (hd : 0<D) (hz : 0<Z) (hXZ : Nat.Coprime X Z)
    (he : Relation (Y^2) (X^3) (D*Z^6))
    (hR : 0<R) (hU : 0<U) (hm : Missing D Z R) (hu : Singles Z U) :
    Z^4 < 2^1500 * R^70 * U^15 := by
  by_cases h : Z = 1
  · rw [h, one_pow]
    have ha := Nat.le_mul_of_pos_right (2^1500) (pow_pos hR 70)
    have hb := Nat.le_mul_of_pos_right (2^1500*R^70) (pow_pos hU 15)
    exact lt_of_lt_of_le (one_lt_pow₀ (by decide) (by decide)) (ha.trans hb)
  have hx : 0 < X := by
    by_contra! hh
    have ee := hXZ.gcd_eq_one
    rw [show X=0 by omega,Nat.gcd_zero_left] at ee
    contradiction
  have hy : 0 < Y := by
    by_contra! hh
    have hn := hXZ.pow_left 3
    have dz := dvd_mul_of_dvd_right (dvd_pow_self Z (by decide : 6 ≠ 0)) D
    have df := divides_third (show Relation (Y^2) (D*Z^6) (X^3) by
      unfold Relation at *; omega) (show Z ∣ Y^2 by simp [show Y=0 by omega]) dz
    exact h (Nat.eq_one_of_dvd_one (hn.gcd_eq_one ▸ Nat.dvd_gcd df (dvd_refl _)))
  have ub := (reduce loss hx hy hd hz hXZ he hR hU hm hu).2
  apply (pow_lt_pow_iff_left₀ (by omega : 0 ≤ Z^4) (Nat.zero_le _) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  exact ub.trans_le (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))))

/-- Here the powers of R and U are integers, even for U not square. -/
theorem mordell_bound (loss : SixLoss) {D X Y : ℤ} {Z : ℕ}
    (hD : D ≠ 0) (hZ : 0 < Z) (hc : Nat.Coprime X.natAbs Z)
    (eq : Y^2 = X^3 + D * (Z:ℤ)^6) :
    Z^4 < 2^1500 * (missed D.natAbs Z)^70 * (singles Z)^15 := by
  have hd := Int.natAbs_pos.mpr hD
  exact bound_nat loss hd hZ hc (signed_relation eq)
    (product_pos D.natAbs (fun p => 5 ≤ p ∧ ¬ p ∣ Z))
    (product_pos Z (fun p => 5 ≤ p ∧ ¬ p^2 ∣ Z)) (missed_ok _ _ hd) (singles_ok _ hZ)

/-- An integer form of the exponent bound, with all quantifiers including
the coefficient D and the point. This works for arbitrary exponents k ≥ 2. -/
theorem exponent_bound (loss : SixLoss) {D X Y : ℤ} {z k : ℕ}
    (hD : D ≠ 0) (hz : 2 ≤ z) (hk : 2 ≤ k) (hc : Nat.Coprime X.natAbs (z^k))
    (eq : Y^2 = X^3 + D * ((z^k:ℕ):ℤ)^6) :
    2^(4*k) < 2^1500 * (radical D.natAbs)^70 := by
  have hd := Int.natAbs_pos.mpr hD
  have hr : 0 < radical D.natAbs :=
    Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have hm : Missing D.natAbs (z^k) (radical D.natAbs) := by
    intro p hp _ hpD _
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) (hp.mem_primeFactors hpD hd.ne')
  have hu : Singles (z^k) 1 := by
    intro p hp _ hdv hnd
    exact (hnd ((pow_dvd_pow _ hk).trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hdv) _))).elim
  have ub := bound_nat loss hd (pow_pos (by omega : 0 < z) k) hc (signed_relation eq)
    hr (by decide) hm hu
  rw [one_pow,mul_one,← pow_mul,mul_comm k 4] at ub
  exact (Nat.pow_le_pow_left hz _).trans_lt ub

end SFC12.Denom
#print SFC12.Denom.SixLoss
#check SFC12.Denom.reduce
#print axioms SFC12.Denom.reduce
#check SFC12.Denom.mordell_bound
#check SFC12.Denom.exponent_bound
#print axioms SFC12.Denom.mordell_bound
#print axioms SFC12.Denom.exponent_bound
