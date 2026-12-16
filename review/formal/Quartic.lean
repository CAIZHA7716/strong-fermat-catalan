import Profiles
import UniformHeight

/-! The 12-point comparison on split fourth powers. For odd primes both
orders are multiples of n. At 2 one order may be n-2. The two weak local
inequalities for q=2 used below are *averages* over the 12 marks. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FC.Quartic
open Real Factors Refined FC.Uniform Gain

def depth (n : ℕ) := if n=6 then 6 else 7
def increment := avg (short f (1/2) (1/2) 0.241) (long f (1/2) (1/2) 0.183)
def oddStart (n q : ℕ) : ℝ := if n=6 then
    if q=3 then at3 (short f (3/2) (1/2) 0.465) (long f (5/2) (3/2) 0.806)
    else avg (short f 3 2 1.364) (long f 3 2 1.037)
  else if q=3 then at3 (short f 2 1 0.835) (long f 3 2 1.037)
  else avg (short f (7/2) (5/2) 1.618) (long f (7/2) (5/2) 1.229)

def h₂ (c : ℕ) := if c=0 then (3:ℝ)/2 else Local12.h₂ c
def two (b c : ℕ) : ℝ := if b=0 then -Local24.loss2 (h₂ c)
    else if b=4 then avg (short f 2 1 0.835) (long f 2 1 0.537)
    else avg (short f (3/2) (1/2) 0.465) (long f (3/2) (1/2) 0.269)+((b:ℝ)-5)*increment

def lower (n q b c : ℕ) : ℝ :=
  if q=2 then two b c
  else if b=0 then (if q=3 then -Local24.loss3 (1/2) else 0)
  else oddStart n q+((b:ℝ)-depth n)*increment

def WideOrder (n q b : ℕ) : Prop := b=0 ∨ n≤b ∨ (q=2 ∧ n≤b+2)

theorem split_order {n d g u : ℕ} (hg : g=1 ∨ g=2) (hd : 0<d)
    (hp : g^2*d=u^n) (q : ℕ) : WideOrder n q (d.factorization q) := by
  have hg2 : g^2≠0 := by rcases hg with rfl|rfl <;> decide
  have he := congrArg (fun t : ℕ => t.factorization q) hp
  simp only [Nat.factorization_mul hg2 hd.ne',Finsupp.add_apply,fac_pow,fac_small hg] at he
  unfold WideOrder
  by_cases hz : u.factorization q=0
  · rw [hz,mul_zero] at he;omega
  have h := Nat.le_mul_of_pos_right n (show 0<u.factorization q by omega)
  split at he <;> omega

theorem split_orders {n z g d e u v : ℕ} (hp : Pair n (z^2) g d e u v) (q : ℕ) :
    WideOrder n q ((max d e).factorization q) ∧ WideOrder n q ((min d e).factorization q) := by
  have hd := split_order hp.gcdCase hp.prim.2.1 hp.dpow q
  have he := split_order (n:=n) (u:=v) (Or.inl rfl : 1=1 ∨ (1:ℕ)=2) hp.prim.2.2.1
    (by simpa using hp.epow) q
  rcases le_total d e with h|h
  · rw [max_eq_right h,min_eq_left h];exact ⟨he,hd⟩
  · rw [max_eq_left h,min_eq_right h];exact ⟨hd,he⟩

theorem rate_cap (n : ℕ) : rate n ≤ 0.10440 ∧ rate n ≤ increment := by
  have h : 0.11626 < increment := checkFinc
  unfold rate
  split <;> constructor <;> linarith only [h]

theorem active {n b : ℕ} (q : ℕ) (hn : 6≤n) (hb : n≤b) :
    rate n*b ≤ oddStart n q+((b:ℝ)-depth n)*increment + (if q=3 then 5/36 else 0) := by
  have hb' : (depth n:ℝ)≤b := by
    exact_mod_cast (show depth n≤b by unfold depth;split <;> omega)
  have ha : rate n*depth n ≤ oddStart n q + (if q=3 then 5/36 else 0) := by
    unfold oddStart rate depth
    split_ifs <;> norm_num only [Nat.cast_ofNat] <;>
      linarith only [checkF6,checkF3_6,checkF7,checkF3_7]
  nlinarith only [ha,mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr (rate_cap n).2)]

theorem dyadic {n b c : ℕ} (hn : 6≤n) (hb : WideOrder n 2 b) (hc : WideOrder n 2 c) :
    rate n*b ≤ two b c + 5/12 := by
  unfold WideOrder at *
  by_cases h : b=0
  · subst b
    have hd : h₂ c ≤ 3/2 := by
      by_cases h : c=0
      · simp [h,h₂]
      by_cases h4 : c=4
      · norm_num [h₂,Local12.h₂,h4]
      have hc' : (5:ℝ) ≤ c := by exact_mod_cast (show 5≤c by omega)
      simp only [h₂,Local12.h₂,h,ite_false]
      apply max_le (by norm_num)
      split <;> linarith only [hc']
    have hf : Local24.loss2 (h₂ c) ≤ 5/12 :=
      max_le (by norm_num) (by linarith only [hd])
    simp only [two,ite_true,Nat.cast_zero,mul_zero]
    linarith only [hf]
  simp only [two,h,ite_false]
  split
  · next h4 =>
      rw [h4]
      norm_num only [Nat.cast_ofNat]
      linarith only [checkF4,(rate_cap n).1]
  · next h4 =>
      have hb' : (5:ℝ) ≤ b := by exact_mod_cast (show 5≤b by omega)
      nlinarith only [checkF3,(rate_cap n).1,
        mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr (rate_cap n).2)]

theorem local_bound {n q b c : ℕ} (hn : 6≤n) (hb : WideOrder n q b) (hc : WideOrder n q c) :
    rate n * b ≤ lower n q b c + (if q=2 then 5/12 else 0) + (if q=3 then 5/36 else 0) := by
  by_cases hq : q=2
  · subst q
    simpa [lower] using dyadic hn hb hc
  simp only [lower,hq,ite_false,add_zero]
  by_cases h : b=0
  · subst b
    simp only [ite_true]
    split_ifs <;> norm_num [Local24.loss3]
  rw [ite_eq_right h]
  apply active q hn
  unfold WideOrder at hb
  omega

def Comparison (n A B C : ℕ) :=
  ∃ z, Surface (τ A B C) z ∧
    Nonempty (Estimate B C (lower n) (ht A B C/12+log z/2+log 3/4+Fees.fee Fees.F))

def Source : Prop :=
  ∀ (n z g d e u v : ℕ), 6≤n → Pair n (z^2) g d e u v → All12 (max d e) (min d e) →
    Comparison n ((3-g)*z^2) (max d e) (min d e)

theorem read (src : Source) (n z g d e u v : ℕ) (hn : 6≤n) (hp : Pair n (z^2) g d e u v) :
    quarticData n ((3-g)*z^2) (max d e) (min d e) := by
  obtain ⟨z',hs,⟨s⟩⟩ := src _ _ _ _ _ _ _ hn hp (all12 (ordered hp.prim).1 (by omega))
  refine ⟨z',hs,⟨⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,?_,?_⟩⟩⟩
  · linarith only [s.globalBound,Fees.costF]
  · intro q hq
    obtain ⟨hb,hc⟩ := split_orders hp q
    simp only [ite_self,add_zero]
    linarith only [local_bound hn hb hc,s.clusters q hq]

end FC.Quartic
#print axioms FC.Quartic.read
