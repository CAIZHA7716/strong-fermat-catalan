import GaussianBridgeJetActive
import PositiveGainZero

/-! Local inputs at the actual coordinate and its chosen first
coefficient. No minimum-integral or zero-weight gain is postulated. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Gauss
open Gain

variable {K E : Type} [Field K] [Field E] {x z q : ℕ} {v : Val K} {g h m : ℝ}
  {j : Jet.Lift v E} {f : Frame K x z}

def IdleColumns (j : Jet.Lift v E) (f : Frame K x z) (q : ℕ) (g : ℝ) :=
  ∀ s, ((f.X≠0 ∧ s*f.X=f.Y) ∨ (f.Y≠0 ∧ s*f.Y=f.X)) → Jet.Ge v s 0 →
    Zero.Reading j s d5 q g

def ShortColumns (j : Jet.Lift v E) (f : Frame K x z) (q : ℕ) (g m : ℝ) :=
  ∀ s, ShortDir f s → Jet.Ge v s (m/2) →
    Positive.Reading j s d5 q .short (21*m/100) g

def LongColumns (j : Jet.Lift v E) (f : Frame K x z) (q : ℕ) (g m : ℝ) :=
  ∀ s, LongDir f s → Jet.Ge v s (m/2) →
    Positive.Reading j s d5 q .long (4*m/25) g

def Columns (f : Frame K x z) (v : Val K) (q : ℕ) (g : ℝ) :=
  ∃ (E : Type) (_ : Field E) (j : Jet.Lift v E),
    ((q=2 ∨ q=3 ∨ (ord v (B x z f.ι)=0 ∧ ord v (C x z f.ι)=0)) →
      IdleColumns j f q g) ∧
    (q≠2 → q≠3 → ∀ m : ℝ, 5≤m →
      (ord v (B x z f.ι)=m → ShortColumns j f q g m) ∧
      (ord v (C x z f.ι)=m → LongColumns j f q g m))

theorem IdleColumns.valid (h₀ : IdleColumns j f q g) (hq : Nat.Prime q)
    (hh : 0≤h) (hc : Chart f v h) : Zero.Valid d5 q 0 (-h) g := by
  obtain ⟨s,hc,ha,hd⟩ := hc
  exact (h₀ s ha hc).valid (by exact_mod_cast hq.two_le) Positive.supported_d5 hc
    (hd j) le_rfl (neg_nonpos.mpr hh)

theorem ShortColumns.pay (h₀ : ShortColumns j f q g m) (hq : Nat.Prime q)
    (hm : 5≤m) (hs : ShortChart f v (m/2) (3*m/10)) : shortPay m≤g := by
  obtain ⟨s,ha,hc,hd⟩ := hs
  have hp := (h₀ s ha hc.ge).paid (by exact_mod_cast hq.two_le) Positive.supported_d5
    hc.ge (hd j) (by linarith only [hm]) (by linarith only [hm]) (by linarith only [hm])
    (le_refl (0:ℝ))
  simpa only [shortPay,Test.factor,Rat.cast_div,Rat.cast_ofNat,zero_add,add_zero] using
    Test.paid_bound hp

theorem LongColumns.pay (h₀ : LongColumns j f q g m) (hq : Nat.Prime q)
    (hm : 5≤m) (hs : LongChart f v (m/2) (3*m/10)) : longPay m≤g := by
  obtain ⟨s,ha,hc,hd⟩ := hs
  have hp := (h₀ s ha hc.ge).paid (by exact_mod_cast hq.two_le) Positive.supported_d5
    hc.ge (hd j) (by linarith only [hm]) (by linarith only [hm]) (by linarith only [hm])
    (le_refl (0:ℝ))
  simpa only [longPay,Test.factor,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,zero_add,add_zero] using
    Test.paid_bound hp

theorem Columns.query (hc : Columns f v q g) (hq : Nat.Prime q) : ActiveQuery f v q g := by
  obtain ⟨E,inst,j,h₀,h₁⟩ := hc
  by_cases h2 : q=2
  · subst q
    have ho := h₀ (Or.inl rfl)
    simp only [ActiveQuery,JetQuery,ite_true,true_or]
    exact ⟨fun _ h => by simpa using ho.valid hq (by norm_num : (0:ℝ)≤1) h,
      fun _ h => by simpa using ho.valid hq (by norm_num : (0:ℝ)≤1/3) h⟩
  by_cases h3 : q=3
  · subst q
    have ho := h₀ (Or.inr (Or.inl rfl))
    simp only [ActiveQuery,JetQuery,h2,ite_true,ite_false,or_true]
    exact fun _ h => by simpa using ho.valid hq (by norm_num : (0:ℝ)≤1/2) h
  rw [ActiveQuery,ite_eq_right (not_or.mpr ⟨h2,h3⟩)]
  refine ⟨fun hu h => ?_,?_⟩
  · simpa using (h₀ (Or.inr (Or.inr hu))).valid hq le_rfl h
  · intro m hm _
    obtain ⟨hs,hl⟩ := h₁ h2 h3 m hm
    exact ⟨fun hb _ => (hs hb).pay hq hm,fun hc _ => (hl hc).pay hq hm⟩

end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.Columns.query
