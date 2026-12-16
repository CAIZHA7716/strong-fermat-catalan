import DJetZero
import PositiveGainTriple

/-! A fixed reading for the actual coordinate at each place.
Only one branch uses simultaneous access to all three dyadic slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.D
open Jet Gain Six

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
  {A B C q M : ℕ} {g d : ℝ} {s : K} {l : Bool}

def Queries (j : Lift v E) (s : K) (q M : ℕ) (l : Bool) (g : ℝ) :=
  if M=3 then
    if l then Zero.Reading j s d5 2 g else Positive.TripleReading j s g
  else Positive.Reading j s d5 q (dir l) (weight q M l) g

theorem pay (hq : q.Prime) (ha : FC.Uniform.Admissible M q) (hm : M≠0)
    (hr : Queries j s q M l g)
    (hc : Eqv v s (depth q M l)) (hd : Diff j s (slope q M l))
    (he : feeAt (e₃ q) l ≤ d) : target q M l ≤ g+d := by
  unfold Queries at hr
  by_cases h3 : M=3
  · have h2 : q=2 := by unfold FC.Uniform.Admissible at ha;omega
    subst M q
    have hc' : Ge v s (5/2) := hc.ge.down (by norm_num [depth,e₂])
    have hd' : Diff j s (1/2) := hd.down (by norm_num [slope,depth,e₂])
    cases l
    · have hg := (show Positive.TripleReading j s g from hr).short_raw hc' hd'
      norm_num [target,FC.Uniform.rateD,feeAt,e₃] at he ⊢
      linarith only [hg,he]
    · have hg := long_two ((show Zero.Reading j s d5 2 g from hr).valid (by norm_num)
        Positive.supported_d5 hc' hd' (by norm_num) (by norm_num))
      norm_num [target,FC.Uniform.rateD,feeAt,e₃] at he ⊢
      linarith only [hg,he]
  have h₅ : 5≤M := by unfold FC.Uniform.Admissible at ha;omega
  rw [ite_eq_right h3] at hr
  obtain ⟨e1,e2,h₀,h₁,hw⟩ := rows q l (a:=M) (by exact_mod_cast h₅)
  have hh : Test.charged d5 (start q l) (inc l) (dir l) (length M) (feeAt (e₃ q) l) g d := by
    apply hr.charged (by exact_mod_cast hq.two_le) Positive.supported_d5
      (hc.ge.down e1) _ h₀ h₁ hw he
    rw [e2]
    exact hd
  exact (rate q l h₅).trans (Test.charged_bound hh)

namespace Root
variable (r : D.Root K B C)

def Active (j : Lift v E) (q : ℕ) (l : Bool) (g : ℝ) : Prop :=
  ∀ s, Flag r.z r.U l s → Ge v s (depth q (m q (side B C l)) l) →
    Queries j s q ((side B C l).factorization q) l g

def Sample (v : Val K) (q : ℕ) (g : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (j : Lift v E),
    (m q B=0 → m q C=0 → r.Neutral j q g) ∧
    (∀ l, m q (side B C l)≠0 → r.Active j q l g)

variable [CharZero K]

theorem charge (h : D.Input A B C) (hv : Normal v q) (hq : q.Prime)
    (hm : m q (side B C l)≠0) (hr : r.Active j q l g) :
    target q ((side B C l).factorization q) l ≤ g+r.row v := by
  obtain ⟨he,y,hy,hc,hd⟩ := r.active h hv hq j hm
  exact pay hq (h.measured q l) (m_ne hm) (hr y hy hc.ge) hc hd he

theorem bound (h : D.Input A B C) (hv : Normal v q) (hq : q.Prime)
    (hs : r.Sample v q g) :
    lowerD q (B.factorization q) (C.factorization q) ≤ g+r.row v := by
  obtain ⟨E,inst,j,hz,ha⟩ := hs
  by_cases hb : m q B=0
  · by_cases hc : m q C=0
    · exact r.idle h hv hq hb hc (hz hb hc)
    · have hh := r.charge (l:=true) h hv hq hc (ha true hc)
      simpa [target,lowerD,side,m_eq hb,FC.Uniform.rateD] using hh
  · have hc := other hq h.hp.2.2.2.2.2.1 hb
    have hh := r.charge (l:=false) h hv hq hb (ha false hb)
    simpa [target,lowerD,side,m_eq hc,FC.Uniform.rateD] using hh

end Root
end FC.Fibre.D
#print axioms FC.Fibre.D.pay
#print axioms FC.Fibre.D.Root.bound
