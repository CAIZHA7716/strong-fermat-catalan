import SixtyRates
import SixtyCPoles
import Uniform24Local

/-! At a prime dividing a 10-full denominator prime to 6, use a
rational base test at 10 and the earlier incremental test. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Thirteen.Dual.Sixty
open Jet Fibre Refined Real Gain

def baseRow (_q : ℕ) : Duo := ⟨⟨5,4,2.534⟩,⟨5/3,2/3,0.412⟩⟩
def choices (q n : ℕ) (l : Bool) (r : ℝ) :=
  r=wt (baseRow q) more ((n:ℝ)-10) l ∨ r=0

theorem finiteChoices (q n : ℕ) : Choice.FiniteMenu (choices q n) := by
  intro l
  simp only [choices,Set.ofPred_or,Set.ofPred_eq_eq_singleton]
  exact (Set.finite_singleton _).union (Set.finite_singleton _)

def polePay (q n : ℕ) : Pay :=
  (baseRow q).read more spectrum ((n:ℝ)-10) (bonus q)

def demand (q n : ℕ) : ℝ :=
  0.048*(n:ℝ) - (if q=2 then 0.3741 else 0) - (if q=3 then 0.1696 else 0)

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w x : K} {q n : ℕ} {g : ℝ} {l : Bool}

theorem details (q : ℕ) (l : Bool) (h₂ : q≠2) (h₃ : q≠3) {m : ℝ} (hm : 10≤m) :
    0≤wt (baseRow q) more (m-10) l ∧
    Dual24Local.depth q l m=(line (baseRow q) l).contact+(m-10)*(line more l).contact ∧
    Dual24Local.depth q l m-Dual24Local.cost q=
      (line (baseRow q) l).deriv+(m-10)*(line more l).deriv ∧
    0≤Dual24Local.depth q l m ∧
    Dual24Local.depth q l m-Dual24Local.cost q≤Dual24Local.depth q l m := by
  cases l <;> norm_num [Dual24Local.depth,Dual24Local.cost,wt,line,baseRow,more,h₂,h₃] <;>
    repeat' first | apply And.intro | linarith only [hm]

theorem pay_read (h : Marked.Joint spectrum j q z w x (choices q n) g)
    (hp : q.Prime) (h₂ : q≠2) (h₃ : q≠3) (hn : 10≤n) (hy : Dual24Local.PoleChart j z w x q l n) :
    polePay q n l ≤ g+extra v z w x := by
  have hn' : 10≤(n:ℝ) := by exact_mod_cast hn
  have hh : Test.duo (baseRow q) more spectrum ((n:ℝ)-10) (bonus q)
      .short .long l g (extra v z w x) := by
    have hh' := details q l h₂ h₃ hn'
    have he : (if l then 0 else bonus q)≤extra v z w x := by
      refine le_trans ?_ hy.2
      cases l <;> simp [bonus,Dual24Local.credit]
    have hw : choices q n l (wt (baseRow q) more ((n:ℝ)-10) l) := Or.inl rfl
    exact Columns.active (a:=baseRow q) (b:=more) (r:=(n:ℝ)-10) (δ:=bonus q)
      (e:=extra v z w x) (l:=l) (h.columns supported) hp supported hy.1 hw
      hh'.1 hh'.2.1 hh'.2.2.1 hh'.2.2.2.1 hh'.2.2.2.2
      he
  have step := Test.duo_bound (a:=baseRow q) (b:=more) (P:=spectrum) (t:=(n:ℝ)-10)
    (δ:=bonus q) (s:=.short) (l:=.long) (j:=l) (g:=g) (e:=extra v z w x) hh
  simpa only [polePay,Test.factor] using step

theorem pay_average (q : ℕ) (h₂ : q≠2) (h₃ : q≠3) {n : ℕ} (hn : 10≤n) :
    demand q n ≤ (blend (flat (polePay q n false))+3*blend (flat (polePay q n true)))/4 := by
  have ht : 0≤(n:ℝ)-10 := sub_nonneg.mpr (by exact_mod_cast hn)
  have ha : (baseRow q).s.ok ∧ (baseRow q).l.ok := by
    unfold baseRow
    exact ⟨by decide +kernel,by decide +kernel⟩
  have h₀ : Admissible spectrum := by norm_num [Admissible,spectrum]
  have h₁ : 0≤Gain.mass spectrum := by decide +kernel
  have hs := Row.bound (b:=more.s) ha.1 (by decide +kernel) h₀ h₁
    (by norm_num : (0:ℚ)<3/4) ht
  have hl := Row.bound (b:=more.l) ha.2 (by decide +kernel) h₀ h₁
    (by norm_num : (0:ℚ)<1/12) ht
  have es : 0.162 < value (more.s.term spectrum (3/4)) := moreS
  have el : 0.022 < value (more.l.term spectrum (1/12)) := moreL
  have hstep := mul_le_mul_of_nonneg_left es.le ht
  have lstep := mul_le_mul_of_nonneg_left el.le ht
  rw [blend_flat,blend_flat]
  simp only [polePay,Duo.read,splitPay,ite_true,Bool.false_eq_true,ite_false]
  suffices main : demand q n ≤
      (bonus q + value ((baseRow q).s.term spectrum (3/4)) +
        3*value ((baseRow q).l.term spectrum (1/12)) + ((n:ℝ)-10)*0.228)/4 by
    linarith only [hs,hl,hstep,lstep,main]
  have hs0 : 1.543 < value ((baseRow q).s.term spectrum (3/4)) := cS
  have hl0 : 0.130 < value ((baseRow q).l.term spectrum (1/12)) := cL
  simp only [demand,bonus,h₂,h₃,ite_false]
  linarith only [ht,hs0,hl0]

end FC.Thirteen.Dual.Sixty
#print axioms FC.Thirteen.Dual.Sixty.pay_average
