import ColumnChoiceIndex

/-! A single attainable value, including its unique flag charge.
The raw variable is in logarithmic units, before division by mass.
The rows in distinct choices need not have the same reading. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Jet.Choice
open Fibre
variable {K E : Type} [Field K] [Field E] {ν : Val K} {j : Lift ν E}
    {z w x : K} {M : Menu} {extra : Prop} {P : Gain.Profile} {q : ℕ}
    {a : Index K} {raw r : ℝ}

def normed (P : Gain.Profile) (q : ℕ) (raw : ℝ) := raw / ((Gain.mass P:ℝ)*lg q)

def amount (a : Index K) (s : Positive.Column P q) :=
  (s.amount (weight a)-fee a*weight a)*lg q

def Computed (j : Lift ν E) (P : Gain.Profile) (q : ℕ) (a : Index K) (raw : ℝ) :=
  ∃ s : Positive.Column P q,
    s.original (ν (chart a)) (j.w (j.φ (chart a)*j.L (chart a))) ∧ s.uniform ∧
    (neutral a → s.controls (ν (chart a)) (j.w (j.φ (chart a)*j.L (chart a)))) ∧
    raw=amount a s

theorem of_template {t : Positive.Template q} (hq : q.Prime) (hs : Positive.Supported P)
    (ha : Legal ν z w x M extra a)
    (h : t.rows P j.w (j.φ (chart a)) (j.φ (chart a)*j.L (chart a)))
    (hT : neutral a → q<5 → t.upper P j.w (j.φ (chart a)) (j.φ (chart a)*j.L (chart a)))
    (hr : raw=amount a (t.column P)) : Computed j P q a raw := by
  refine ⟨t.column P,h.outputs.jet,t.uniform P,?_,hr⟩
  intro hn
  apply Positive.Column.pairOutputs.jet _ hq (integral ha).1
  by_cases h5 : 5≤q
  · exact (t.column P).large _ _ _ hs h5
  exact (hT hn (by omega)).pairs

def Reads (j : Lift ν E) (P : Gain.Profile) (q : ℕ) (g : ℝ) : Index K → Prop
  | .inl y => Zero.Reading j y P q g
  | .inr (.inl (_,y)) => Zero.Reading j y P q g
  | .inr (.inr (l,y,u)) => Positive.Reading j y P q (direction l) u g

theorem Computed.read (h : Computed j P q a raw) (hq : q.Prime)
    (hp : 0<(Gain.mass P:ℝ)) (hr : raw≤r) : Reads j P q (normed P q r) a := by
  obtain ⟨s,ho,hu,ht,he⟩ := h
  have hl : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hg : (s.amount (weight a)-fee a*weight a)/(Gain.mass P:ℝ) ≤ normed P q r := by
    have hc := div_le_div_of_nonneg_right hr (mul_pos hp hl).le
    rw [he,amount,mul_div_mul_right _ _ hl.ne'] at hc
    exact hc
  rcases a with y|⟨l,y⟩|⟨l,y,u⟩
  · exact ⟨s,ho,hu,ht trivial,by simpa only [weight,fee,zero_mul,sub_zero] using hg⟩
  · exact ⟨s,ho,hu,ht trivial,by simpa only [weight,fee,zero_mul,sub_zero] using hg⟩
  · exact ⟨s,Test.cost (direction l),ho,hu,le_rfl,hg⟩

def Extra (j : Lift ν E) (P : Gain.Profile) (q : ℕ) (z x : K) (extra : Prop) (g : ℝ) :=
  extra → ∀ l y, Flag z x l y → Ge ν y 0 → Zero.Reading j y P q g

theorem assemble {g : ℝ} (h : ∀ a, Legal ν z w x M extra a → Reads j P q g a) :
    Columns j P q z w x M g ∧ Extra j P q z x extra g := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact fun y hy h₀ => h (.inl y) ⟨hy,h₀⟩
  · exact fun l y r h₁ h₂ h₃ h₄ => h (.inr (.inr (l,y,r))) ⟨h₁,h₂,h₃,h₄⟩
  · exact fun he l y hy h₀ => h (.inr (.inl (l,y))) ⟨he,hy,h₀⟩

end FC.Jet.Choice
#print axioms FC.Jet.Choice.of_template
#print axioms FC.Jet.Choice.Computed.read
#print axioms FC.Jet.Choice.assemble
