import LinearJet
import DyadicLowEnd

/-! A common implicit calculation at every odd prime. For a unit T
the derivative of the cleared equation is (9-T²)² times dlog(T).
It also applies where the original map J is ramified above 1. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {T J x : K} {d b : ℝ} {q C : ℕ}

theorem reg_int (j : Lift v E) (t : ℤ) : Reg j (t:K) 0 := by
  rcases t with t | t
  · simpa using reg_nat j t le_rfl
  · rw [Int.cast_negSucc]
    simpa using (reg_nat j (t+1) le_rfl).neg le_rfl

variable [CharZero K]

theorem eta_identity (ht : T≠0) : T^4+18*T^2-27=(8*eta T)*T^3 := by
  unfold eta;field_simp

theorem eta_implicit (ht : Eqv v T 0) (hy : Eqv v (9-T^2) 0)
    (he : Reg j (eta T) 0) : Log j T 0 := by
  have h₈ : Reg j 8 0 := by simpa using reg_nat j 8 le_rfl
  have h₁₈ : Reg j 18 0 := by simpa using reg_nat j 18 le_rfl
  have h₂₇ : Reg j 27 0 := by simpa using reg_nat j 27 le_rfl
  have h := Lin.mono j ht.ge ht.ne
  have hl := ((h 4).add (Lin.scale h₁₈ (h 2))).sub h₂₇.lin
  have hr := Lin.scale (h₈.mul he le_rfl) (h 3)
  have hd := hl.same hr (eta_identity ht.ne)
  have he' := congrArg j.φ (eta_identity ht.ne)
  simp only [map_mul,map_pow,map_sub,map_add,map_ofNat,Nat.cast_ofNat] at he' hd
  have hd' : Ge j.w (j.φ ((9-T^2)^2)*j.L T) 0 := by
    convert hd using 1
    rw [map_pow,map_sub,map_ofNat,map_pow]
    linear_combination -3 * j.L T * he'
  exact (hd'.cancel ((hy.pow 2).map j)).down (by norm_num)

theorem eta_regular (s : Scale v 0 b) (ht : T≠0) (hf : Poles.fibre (T^2) J)
    (hj : Reg j (1-J) 0) (ha : Eqv v (1-J) (2*d))
    (hd : d=0 ∨ 1≤d) (hl : Log j (1-J) (-1)) : Reg j (eta T) 0 := by
  have he := eta_square ht hf
  rw [← he] at ha hl hj
  have hv := (ha.root (by decide)).shift (show 2*d/((2:ℕ):ℝ)=d by norm_num)
  have hn : Eqv v ((2:ℕ):K) 0 := by simpa using s.two
  rcases hd with h|h
  · subst d;rw [mul_zero] at ha
    exact ⟨hv.ge,hj.2.pull_unit ha hn (by decide) le_rfl⟩
  exact (hl.root hv.ne hn (by norm_num)).reg hv (by linarith) (by linarith)

theorem reg_ratio (j : Lift v E) (h : Normal v q) (hc : 0<C) (hC : C.factorization q=0)
    (t : ℤ) : Reg j (((t:ℚ)/C:ℚ):K) 0 := by
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  have hu := normal_unit h hc hC
  have ht := reg_int j t
  refine ⟨?_,ht.2.unitDiv (diff_nat j C).1 ht.1 hu le_rfl⟩
  rw [div_eq_mul_inv];exact (ht.1.mul hu.inv.ge).down (by norm_num)

omit [CharZero K] in
theorem ratio_log (r : RationalLaw j) {t : ℚ} (h : Eqv v (t:K) d) :
    Log j (t:K) (-1) := by
  exact r _ (fun e => h.ne (by rw [e,Rat.cast_zero]))

theorem eta_ratio (j : Lift v E) (hv : Normal v q) (hq : q.Prime) (h₂ : q≠2)
    (hc : 0<C) (hC : C.factorization q=0) {t : ℤ} {a : ℕ}
    (ha : 0<a) (heq : ((C:ℤ)-t).natAbs=a^2)
    (ht : T≠0) (hf : Poles.fibre (T^2) (((t:ℚ)/C:ℚ):K)) :
    Reg j (eta T) 0 := by
  have s := normal_at hv
  unfold At at s
  rw [ite_eq_right h₂] at s
  have he := signed_quot_value hv hc hC ha heq
  rw [← ratio_sub K hc t,Nat.cast_ofNat] at he
  have hq' := (reg_one j le_rfl).sub (reg_ratio j hv hc hC t) le_rfl
  apply eta_regular s ht hf hq' he
  · by_cases hz : a.factorization q=0
    · left;rw [hz,Nat.cast_zero]
    · right;exact_mod_cast (by omega : 1≤a.factorization q)
  rw [← Rat.cast_one,← Rat.cast_sub] at he ⊢
  exact ratio_log (rational_law j hv hq) he

end FC.Jet
#print axioms FC.Jet.eta_implicit
#print axioms FC.Jet.eta_ratio
