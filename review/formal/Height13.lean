import ThirteenMarks
import Trace13
import Precise

/-! Reuse of the 6- and 24-point comparisons at exponent 13.
At 3 the two pole clusters are charged separately. The only new
order-one-prime term comes from primes different from 2 and 3.
This file assumes the two geometric comparisons, not a class number. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.Thirteen
open Real Refined Local24

theorem three_poles {m : ℝ} (hm : 13≤m) :
    (3*loss3 (max (1/2) (3-1/2-(1/3+m/18))) + loss3 (1/2))/4 ≤ 71/144 ∧
    (71:ℝ)/144 ≤ 37/72 := by
  have h : max (1/2) (3-1/2-(1/3+m/18)) ≤ 13/9 :=
    max_le (by norm_num) (by linarith only [hm])
  generalize max (1/2) (3-1/2-(1/3+m/18)) = u at h ⊢
  have ht : max 0 ((2*u-1)/9) ≤ 17/81 := max_le (by norm_num) (by linarith only [h])
  norm_num [loss3]
  linarith only [h,ht]

theorem two13 {b c : ℕ} (hb : 3 ∣ b) (hc : c=0 ∨ c=13 ∨ 26≤c) :
    0.050048*(b:ℝ) ≤ atTwo b c + 1/6 := by
  exact two_large hb (by omega)

def Extra (q c : ℕ) : ℝ :=
  if q=2 ∨ q=3 then 0 else if c=13 then 5/48 else 0

theorem local13 {q b c : ℕ} (hb : 3∣b) (hc : c=0 ∨ c=13 ∨ 26≤c) :
    0.050048 * (b:ℝ) ≤ localGain q b c + Extra q c +
       (if q=2 then 1/6 else 0) + (if q=3 then 37/72 else 0) := by
  by_cases h2 : q=2
  · subst q;simpa [localGain,Extra] using two13 hb hc
  by_cases h3 : q=3
  · subst q;simpa [localGain,Extra] using three hb
  simp only [localGain,Extra,h2,h3,ite_false,or_self,add_zero]
  by_cases h : c=13
  · subst c
    by_cases h0 : b=0
    · subst b;norm_num [ordinary]
    have h4 := other (c:=0) hb (Or.inl rfl)
    simp only [ordinary,h0,ite_false,show (0:ℕ)≠17 by decide] at h4 ⊢
    simp only [ite_true]
    linarith only [h4]
  have h4 := other (c:=c) hb (by omega)
  simpa only [show c≠17 by omega,h,ite_false] using h4

theorem multiplicities (c q : ℕ) :
    (c^13).factorization q=0 ∨ (c^13).factorization q=13 ∨ 26≤(c^13).factorization q := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  omega

theorem shape_safe {c : ℕ} (h : Shape c) : NoSimple c := by
  obtain ⟨u,rfl⟩ := h
  intro q _ hq
  by_cases hz : u=0
  · simp [hz]
  rw [Nat.factorization_mul (by decide : (3:ℕ)≠0) (pow_ne_zero 2 hz),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.prime_three.factorization,
      Finsupp.single_apply,ite_eq_right (Ne.symm hq)]
  omega

theorem extra_none {c : ℕ} (h : NoSimple c) (q : ℕ) : Extra q ((c^13).factorization q)=0 := by
  unfold Extra
  split
  · rfl
  · next hq =>
      have he := h q (by omega) (by omega)
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,ite_eq_right (by omega)]

/-- cover6plus applies to C>0 in either ordering.
For C<0, |B|=A+|C| and z=2 is allowed by the same surface equation. -/
structure Sources : Prop where
  cover24 : ∀ a b c : ℕ, Primitive (a^2) (b^3) (c^13) → c^13 ≤ b^3 →
    ∀ t : ℤ, t.natAbs=b^3 → ((c^13:ℕ)-t:ℤ).natAbs=a^2 → All24 t (c^13) →
    Nonempty (Estimate (b^3) (c^13) rawGain (rawAmount24 t (c^13)))
  cover6plus : ∀ a b c : ℕ, Primitive (a^2) (b^3) (c^13) →
    (a^2+b^3=c^13 ∨ b^3+c^13=a^2) → All6 → D6 13 (a^2) (b^3) (c^13)
  cover6minus : ∀ a b c : ℕ, Primitive (a^2) (b^3) (c^13) →
    a^2+c^13=b^3 → Negative a c → D6 13 (a^2) (b^3) (c^13)

theorem small_power {Y J : ℕ} (h0 : 0<Y) (h : lg Y < (J:ℝ)*log 2) : Y<2^J := by
  have h1 : (0:ℝ)<(Y:ℝ) := by exact_mod_cast h0
  unfold lg at h
  rw [← log_pow] at h
  have hd := (log_lt_log_iff h1 (by positivity : (0:ℝ)<2^J)).mp h
  exact_mod_cast hd

theorem safe_bound (src : Sources) {a b c : ℕ} (hp : Primitive (a^2) (b^3) (c^13))
    (hc : c^13≤b^3) (ns : NoSimple c) : max (b^3) (c^13)<2^221 := by
  obtain ⟨t,ht,hs,hh⟩ := signed24 hp
  obtain ⟨s⟩ := transfer24 hp.2.2.1 (order_ge (by decide : 6≤13) c 2)
    (src.cover24 _ _ _ hp hc t ht hs hh)
  have d : Ledger (b^3) (c^13) 13 0.050048 0 (1/6) (37/72)
      (lg (max (b^3) (c^13))/24+K) := by
    refine ⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,
      s.globalBound.trans (amount_bound ht hp.2.2.1),?_⟩
    intro q hq
    have hb : 3∣(b^3).factorization q := by
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul];simp
    have hl := local13 (q:=q) hb (multiplicities c q)
    rw [extra_none ns] at hl
    simp only [ite_self,add_zero]
    linarith only [hl,s.clusters q hq]
  have h := d.combine (by decide)
  rw [max_eq_left hc] at h ⊢
  have hl : lg (b^3) < (221:ℕ)*log 2 := by
    norm_num only [Nat.cast_ofNat]
    linarith only [h,boundK,log_two_gt_d9]
  exact small_power hp.2.1 hl

theorem general24 (src : Sources) {a b c : ℕ} (hp : Primitive (a^2) (b^3) (c^13))
    (hc : c^13≤b^3) :
    (0.050048-1/24)*lg (b^3) ≤ 1.27953 + (5/624)*lg (c^13) := by
  obtain ⟨t,ht,hs,hh⟩ := signed24 hp
  obtain ⟨s⟩ := transfer24 hp.2.2.1 (order_ge (by decide : 6≤13) c 2)
    (src.cover24 _ _ _ hp hc t ht hs hh)
  have d : Ledger (b^3) (c^13) 13 0.050048 (5/48) (1/6) (37/72)
      (lg (max (b^3) (c^13))/24+K) := by
    refine ⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,
      s.globalBound.trans (amount_bound ht hp.2.2.1),?_⟩
    intro q hq
    have hb : 3∣(b^3).factorization q := by
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul];simp
    have hl := local13 (q:=q) hb (multiplicities c q)
    have he : Extra q ((c^13).factorization q) ≤
        (if (c^13).factorization q=13 then 5/48 else 0) := by
      unfold Extra;split_ifs <;> norm_num
    linarith only [hl,s.clusters q hq,he]
  have h := d.combine (by decide)
  rw [max_eq_left hc] at h
  have hd := rare_bound (c^13) 13
  norm_num only [Nat.cast_ofNat] at hd
  linarith only [h,hd,boundK]

theorem six_or_shape (src : Sources) {a b c : ℕ} (hp : Primitive (a^2) (b^3) (c^13)) :
    (c^13≤b^3 ∧ Shape c) ∨ D6 13 (a^2) (b^3) (c^13) := by
  rcases hp.2.2.2.2.2.2 with h|h|h
  · exact Or.inr (src.cover6plus _ _ _ hp (Or.inl h) (fun _ _ _ => Mark.nonrat6))
  · have ha : 0<a := by
      have ha' := hp.1
      by_contra! hz
      simp [show a=0 by omega] at ha'
    have hc : 0<c := by
      have he := hp.2.2.1
      by_contra! hz;simp [show c=0 by omega] at he
    exact (shape_or_negative ha hc).imp (fun hs => ⟨by omega,hs⟩) (src.cover6minus _ _ _ hp h)
  · exact Or.inr (src.cover6plus _ _ _ hp (Or.inr h) (fun _ _ _ => Mark.nonrat6))

end FC.Thirteen
#print axioms FC.Thirteen.safe_bound
#print axioms FC.Thirteen.general24
#print axioms FC.Thirteen.six_or_shape
