import OcticJetBasis

/-! Evaluating and selecting real octic columns. The full logarithmic
value of the attained choice bounds every reading at this place. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Octic
open Jet Gain Spectral

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
  {x y n B z q t : ℕ} {u g : ℝ} {a : Index K}

def amount (B : ℕ) (a : Index K) (s : Positive.Column f3 q) :=
  (s.amount (weight B q a)-fee a*weight B q a)*lg q

def Computed (B : ℕ) (j : Lift v E) (q : ℕ) (a : Index K) (raw : ℝ) :=
  ∃ s : Positive.Column f3 q,
    s.original (v (chart a)) (j.w (j.φ (chart a)*j.L (chart a))) ∧ s.uniform ∧
    (neutral a → s.controls (v (chart a)) (j.w (j.φ (chart a)*j.L (chart a)))) ∧
    raw=amount B a s

theorem of_template {T : Positive.Template q} {r : Root K B z} {support : Prop}
    (hq : q.Prime) (ha : r.Legal v q support a)
    (h : T.rows f3 j.w (j.φ (chart a)) (j.φ (chart a)*j.L (chart a)))
    (hT : neutral a → q<5 → T.upper f3 j.w (j.φ (chart a)) (j.φ (chart a)*j.L (chart a)))
    (hr : u=amount B a (T.column f3)) : Computed B j q a u := by
  refine ⟨T.column f3,h.outputs.jet,T.uniform f3,?_,hr⟩
  intro hn
  apply Positive.Column.pairOutputs.jet _ hq ha.integral.1
  by_cases h5 : 5≤q
  · exact (T.column f3).large _ _ _ Positive.supported_f3 h5
  exact (hT hn (by omega)).pairs

def Reads (B : ℕ) (j : Lift v E) (q : ℕ) (g : ℝ) : Index K → Prop
  | .inl y => Zero.Reading j y f3 q g
  | .inr (l,y) => Positive.Reading j y f3 q (dir l) (charge B q l) g

theorem Computed.read (h : Computed B j q a u) (hq : q.Prime) (he : u≤g) :
    Reads B j q (Choice.normed f3 q g) a := by
  obtain ⟨s,ho,hu,ht,hr⟩ := h
  have hl : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hg := div_le_div_of_nonneg_right he (mul_pos Positive.supported_f3.mass_pos hl).le
  rw [hr,amount,mul_div_mul_right _ _ hl.ne'] at hg
  rcases a with y|⟨l,y⟩
  · exact ⟨s,ho,hu,ht trivial,by simpa only [weight,fee,zero_mul,sub_zero,Choice.normed] using hg⟩
  · exact ⟨s,Test.cost (dir l),ho,hu,le_rfl,hg⟩

abbrev Evaluator (K : Type) := ℕ → ℕ → Index K → ℝ

namespace Root
variable (r : Root K B z) (p : PlacesData K B (z^4))

def request (q t : ℕ) := r.Legal (p.v q t) q (q∈p.p.S)

def single (value : Evaluator K) :=
  ∀ q, Nat.Prime q → ∀ t∈p.p.above q,
    ∃ (E : Type) (_ : Field E) (j : Lift (p.v q t) E),
      ∀ a, r.request p q t a → Computed B j q a (value q t a)

theorem getSample (hp : Input x z B) (hb : m q B≠0 → 7≤m q B)
    (hq : q.Prime) (j : Lift (p.v q t) E)
    (upper : ∀ a, r.request p q t a → ∃ u, Computed B j q a u ∧ u≤g) :
    r.Sample (p.v q t) q (Choice.normed f3 q g) := by
  refine ⟨E,_,j,?_⟩
  split
  · intro s hs hc
    obtain ⟨_,hv,he⟩ := upper (.inl s) ⟨hs,hc⟩
    exact hv.read hq he
  next hm =>
    have hs : q∈p.p.S := p.p.left (Nat.mem_primeFactors.mpr ⟨hq,m_ne hm,hp.hb.ne'⟩)
    constructor
    · intro s ha hc
      obtain ⟨_,hv,he⟩ := upper (.inr (false,s)) ⟨hs,hb hm,ha,hc⟩
      exact hv.read hq he
    · intro s ha hc
      obtain ⟨_,hv,he⟩ := upper (.inr (true,s)) ⟨hs,hb hm,ha,hc⟩
      exact hv.read hq he

theorem chooseAt [CharZero K] (hp : Input x z B) (hb : ∀ q, m q B≠0 → 7≤m q B)
    {value : Evaluator K} (hs : r.single p value) (q t : ℕ) :
    ∃ a, q.Prime → t∈p.p.above q → r.request p q t a ∧
      r.Sample (p.v q t) q (Choice.normed f3 q (value q t a)) := by
  classical
  by_cases ht : q.Prime ∧ t∈p.p.above q
  · obtain ⟨E,inst,j,hj⟩ := hs q ht.1 t ht.2
    obtain ⟨a,u,ha,⟨rfl,_⟩,hm⟩ := Choice.maximize (legal:=r.request p q t)
      (F:=fun a u => value q t a=u ∧ Computed B j q a u)
      (r.finite _ _ _) (r.nonempty _ _ _) (fun a ha => ⟨_,rfl,hj a ha⟩)
    refine ⟨a,fun _ _ => ⟨ha,r.getSample p hp (hb q) ht.1 j ?_⟩⟩
    intro b hb
    obtain ⟨u,⟨_,hu⟩,h₁⟩ := hm b hb
    exact ⟨u,hu,h₁⟩
  exact ⟨.inl 0,fun hq hl => (ht ⟨hq,hl⟩).elim⟩

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.of_template
#print axioms FC.Fibre.Octic.Root.chooseAt
