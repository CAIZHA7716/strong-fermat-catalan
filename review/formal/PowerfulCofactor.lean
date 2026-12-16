import PowerfulPrimorial

/- A powerful cofactor with no prime divisor up to 3200, below 2^58,
   has to be a square or a cube. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace FC.Multiplicity.Primorial
open Refined
variable {n r s : ℕ}

theorem gcd_squared (hn : 0<n) (h : Orders 2 n) : n % (n.gcd P)^2=0 := by
  have hs := pfree.squarefree_of_dvd (Nat.gcd_dvd_right n P)
  have hnz := hs.ne_zero
  apply Nat.mod_eq_zero_of_dvd
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hnz) hn.ne').mp
  intro q
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have hl := (Nat.factorization_le_iff_dvd hnz hn.ne').mpr (Nat.gcd_dvd_left n P) q
  have hu := (Nat.squarefree_iff_factorization_le_one hnz).mp hs q
  have := h q
  omega

theorem inherits (h : Orders 2 (r*s)) (hc : r.Coprime s) : Orders 2 r := by
  intro q
  by_cases hz : r.factorization q=0
  · exact .inl hz
  have hq : q∈r.primeFactors := Finsupp.mem_support_iff.mpr hz
  rw [← Nat.factorization_eq_of_coprime_left hc
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq)]
  exact h q

theorem small_cofactor (hn : 0<n) (h : Orders 2 n) (hu : n<2^58) (hc : n.Coprime P) :
    ∃ m : ℕ, n=m^2 ∨ n=m^3 := by
  obtain ⟨r,s,he⟩ := decomposition hn h
  have hr : 0<r := by by_contra! h0;simp [he,show r=0 by omega] at hn
  have hs : 0<s := by by_contra! h0;simp [he,show s=0 by omega] at hn
  by_cases h1 : r≤3200
  · have hd : r∣n := by rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self r (by decide : 2≠0)) _
    refine ⟨s, Or.inr ?_⟩
    simpa only [small_unit hr h1 (hc.of_dvd_left hd),one_pow,one_mul] using he
  by_cases h2 : s≤3200
  · have hd : s∣n := by rw [he];exact dvd_mul_of_dvd_right (dvd_pow_self s (by decide : 3≠0)) _
    refine ⟨r, Or.inl ?_⟩
    simpa only [small_unit hs h2 (hc.of_dvd_left hd),one_pow,mul_one] using he
  have h3 : 3201^2*3201^3≤n := by
    rw [he]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 3)
  omega

theorem necessary (hn : 0<n) (h : Orders 2 n) (hu : n<2^58) :
    let g := Nat.gcd n P
    let t := n / Nat.gcd n (g^64)
    n % g^2 = 0 ∧ (Nat.gcd t P = 1 → ∃ m : ℕ, t=m^2 ∨ t=m^3) := by
  intro g t
  refine ⟨gcd_squared hn h,?_⟩
  intro ht
  let e := n.gcd (g^64)
  have he : t*e=n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ht' : t.Coprime P := ht
  have hc : t.Coprime e := (Nat.Coprime.pow_right 64
    (ht'.of_dvd_right (Nat.gcd_dvd_right n P))).of_dvd_right (Nat.gcd_dvd_right _ _)
  have hn' : 0<t := Nat.pos_of_ne_zero (by intro h0;rw [h0,zero_mul] at he;omega)
  exact small_cofactor hn' (inherits (by rw [he];exact h) hc) ((Nat.div_le_self _ _).trans_lt hu) ht'

end FC.Multiplicity.Primorial
#print axioms FC.Multiplicity.Primorial.necessary
