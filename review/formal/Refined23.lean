import Mahler
import Marks12
import Local6
import Local24

/-! Closer interface to the two geometric applications on (2,3,n).
Each estimate below still needs an external proof from the spectral
comparison and the valuation analysis. No height or sieve cutoff is an input.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FC.Refined
open Real Mark

structure Estimate (B C : ℕ) (lower : ℕ → ℕ → ℕ → ℝ) (bound : ℝ) where
  S : Finset ℕ
  supportB : B.primeFactors ⊆ S
  supportC : C.primeFactors ⊆ S
  two : 2 ∈ S
  three : 3 ∈ S
  gain : ℕ → ℝ
  globalBound : ∑ q ∈ S, gain q * lg q ≤ bound
  clusters : ∀ q ∈ S, lower q (B.factorization q) (C.factorization q) ≤ gain q

def amount24 (t : ℤ) (C : ℕ) :=
  (Mahler.coverPoly t C).logMahlerMeasure / 24 + log 2 / 2 + log 3 / 4 + Fees.fee Fees.F

/-- Input BEFORE crediting the dyadic content on the left. -/
def rawAmount24 (t : ℤ) (C : ℕ) :=
  (Mahler.complexModel t C).logMahlerMeasure/24 + log 2/2 + log 3/4 + Fees.fee Fees.F

theorem transfer24 {B C : ℕ} {t : ℤ} (hc : 0<C)
    (h : C.factorization 2=0 ∨ 6≤C.factorization 2)
    (raw : Nonempty (Estimate B C Local24.rawGain (rawAmount24 t C))) :
    Nonempty (Estimate B C Local24.localGain (amount24 t C)) := by
  obtain ⟨s⟩ := raw
  let δ := Mahler.credit (C.factorization 2)
  let g := fun q : ℕ => s.gain q + if q=2 then δ else 0
  refine ⟨⟨s.S,s.supportB,s.supportC,s.two,s.three,g,?_,?_⟩⟩
  · simp only [g,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',s.two,ite_true]
    have h1 := s.globalBound
    have h2 : lg 2=log 2 := by simp [lg]
    rw [h2]
    unfold amount24 δ
    unfold rawAmount24 at h1
    linarith only [h1,Mahler.log_scaling t hc h]
  · intro q hq
    rw [Local24.adjust]
    unfold g δ
    by_cases he : q=2
    · subst q
      exact add_le_add_left (s.clusters 2 hq) _
    simp only [he,ite_false,add_zero]
    exact s.clusters q hq

def amount6 (A B C : ℕ) (z : ℝ) :=
  ht A B C / 6 + log z / 2 + log 3 / 4 + Fees.fee Fees.F2

def All24 (t : ℤ) (C : ℕ) :=
  ∀ ζ U : ℂ, standard ζ → fiber24 (U^6) (((t:ℚ)/C:ℚ):ℂ) → ¬ RationalPoint ζ U

def All6 := ∀ (ζ U : ℂ) (r : ℝ), standard ζ → r≠0 →
    U^3*(1-(r:ℂ))=1+r → ¬ RationalPoint ζ U

def D6 (k A B C : ℕ) :=
  ∃ x z, Local6.Surface A B C x z ∧
    Nonempty (Estimate C B (fun q m _ => Local6.localGain k q m) (amount6 A B C z))

structure Sources23 : Prop where
  cover24 : ∀ a b c n : ℕ, 17 ≤ n → Primitive (a^2) (b^3) (c^n) →
    mx (a^2) (b^3) (c^n) ≤ 2*b^3 →
    ∀ t : ℤ, t.natAbs=b^3 → ((c^n:ℕ)-t:ℤ).natAbs=a^2 → All24 t (c^n) →
    Nonempty (Estimate (b^3) (c^n) Local24.rawGain (rawAmount24 t (c^n)))
  cover6 : ∀ a b c n : ℕ, 17 ≤ n → Primitive (a^2) (b^3) (c^n) →
    b^3<c^n → (a^2+b^3=c^n ∨ b^3+c^n=a^2) → All6 → D6 17 (a^2) (b^3) (c^n)

theorem order_ge {k n : ℕ} (hn : k ≤ n) (x q : ℕ) :
    (x^n).factorization q=0 ∨ k≤(x^n).factorization q := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hz : x.factorization q=0
  · simp [hz]
  · exact Or.inr (hn.trans (Nat.le_mul_of_pos_right n (by omega)))

theorem d6_ledger {k n A B c : ℕ} (hk : k=13 ∨ k=17) (hn : k ≤ n)
    (d : D6 k A B (c^n)) :
    Nonempty (Ledger (c^n) B 1 (Local6.rate k) 0 0 (1/4) (ht A B (c^n)/6 + cost6)) := by
  obtain ⟨x,z,h,⟨s⟩⟩ := d
  refine ⟨⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,?_,?_⟩⟩
  · apply s.globalBound.trans
    unfold amount6 cost6
    linarith only [Local6.surface_le h,Fees.costF2]
  · intro q hq
    have hb := Local6.local_bound (q:=q) hk (order_ge hn c q)
    have h1 : Local6.localGain k q ((c^n).factorization q) ≤ s.gain q := s.clusters q hq
    simp only [ite_self,add_zero]
    linarith only [hb,h1]

theorem signed24 {A B C : ℕ} (h : Primitive A B C) :
    ∃ t : ℤ, t.natAbs=B ∧ ((C:ℤ)-t).natAbs=A ∧ All24 t C := by
  have h1 : ∃ t : ℤ, t.natAbs=B ∧ ((C:ℤ)-t).natAbs=A := by
    rcases h.2.2.2.2.2.2 with h|h|h
    · exact ⟨B,by omega⟩
    · exact ⟨B,by omega⟩
    · exact ⟨-(B:ℤ),by omega⟩
  obtain ⟨t,ht,ht'⟩ := h1
  have ht0 : t≠0 := by have := h.2.1;omega
  have hc := h.2.2.1
  have hj : (t:ℚ)/C≠0 := div_ne_zero (by exact_mod_cast ht0) (by positivity)
  exact ⟨t,ht,ht',fun _ _ hζ hf => nonrat24 hζ hj hf⟩

def K := log 1249 / 24 + log 2 / 2 + log 3 / 4 - 0.31891

theorem amount_bound {B C : ℕ} {t : ℤ} (hb : t.natAbs=B) (hc : 0<C) :
    amount24 t C ≤ lg (max B C)/24 + K := by
  have hb' : ‖(t:ℂ)‖ ≤ (max B C:ℕ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast (show t.natAbs≤max B C by omega)
  have hc' : ‖(C:ℂ)‖ ≤ (max B C:ℕ) := by
    rw [_root_.norm_natCast]
    exact_mod_cast le_max_right B C
  have h := Mahler.log_bound hb' hc' (by exact_mod_cast hc.ne')
  unfold amount24 K lg
  linarith only [h,Fees.costF]

theorem boundK : K + log 2/6 + 37/72 * log 3 < 1.27953 := by
  have hx : log 1249 < log 2 + 4*log 5 := by
    have h := log_lt_log (by norm_num : (0:ℝ)<1249) (by norm_num : (1249:ℝ)<2*5^4)
    rw [log_mul (by norm_num) (by positivity),log_pow] at h
    norm_num at h
    exact h
  unfold K
  linarith only [hx,Fees.log5.2,log_two_lt_d9,log_three_lt_d9]

def Data24 (B C : ℕ) := Nonempty (Ledger B C 17 0.050048 (1/48) (1/6) (37/72)
    (lg (max B C)/24+K))

theorem read24 (src : Sources23) {a b c n : ℕ} (hn : 17≤n)
    (h : Primitive (a^2) (b^3) (c^n)) (hm : mx (a^2) (b^3) (c^n) ≤ 2*b^3) :
    Data24 (b^3) (c^n) := by
  obtain ⟨t,ht,hh,hp⟩ := signed24 h
  obtain ⟨s⟩ := transfer24 h.2.2.1 (order_ge (by omega : 6≤n) c 2)
    (src.cover24 a b c n hn h hm t ht hh hp)
  refine ⟨⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,
    s.globalBound.trans (amount_bound ht h.2.2.1),?_⟩⟩
  intro q hq
  have hb : 3∣(b^3).factorization q := by rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul];simp
  have hl := Local24.local_bound q hb (order_ge hn c q)
  have hg := s.clusters q hq
  linarith only [hg,hl]

theorem read6 (src : Sources23) {a b c n : ℕ} (hn : 17≤n)
    (h : Primitive (a^2) (b^3) (c^n)) (hu : b^3<c^n) :
    Nonempty (Ledger (c^n) (b^3) 1 0.17730 0 0 (1/4) (ht (a^2) (b^3) (c^n)/6 + cost6)) := by
  have he : a^2+b^3=c^n ∨ b^3+c^n=a^2 := by have := h.2.2.2.2.2.2;omega
  exact d6_ledger (Or.inr rfl) hn
    (src.cover6 a b c n hn h hu he (fun _ _ _ hζ hr hf => nonrat6 hζ hr hf))

end FC.Refined
#print axioms FC.Refined.read24
#print axioms FC.Refined.read6
