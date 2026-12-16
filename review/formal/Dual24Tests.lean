import Dual24Profile
import Dual24LocalPoles
import ThirteenScalar
import MarkedChoice

/-! Positive tests in the dual chart. One quartic block has six
short flags, three blocks have long flags. The parameter measuring
excess depth is nonnegative at every pole, including 2 and 3. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Thirteen.Dual
open Jet Fibre Refined Real

open Gain
def baseRow (q : ℕ) : Duo :=
  if q=2 then ⟨⟨9/2,5/2,1.839⟩,⟨13/6,1/6,0.103⟩⟩
  else if q=3 then ⟨⟨5,3,2.207⟩,⟨8/3,2/3,0.412⟩⟩
  else ⟨⟨13/2,11/2,3.322⟩,⟨13/6,7/6,0.625⟩⟩

def more : Duo := ⟨⟨1/2,1/2,0.259⟩,⟨1/6,1/6,0.0655⟩⟩
def bonus (q : ℕ) : ℝ := if q=3 then 1/2 else 0
def choices (q n : ℕ) (l : Bool) (r : ℝ) :=
  r=wt (baseRow q) more ((n:ℝ)-13) l ∨ r=0

theorem finiteChoices (q n : ℕ) : Choice.FiniteMenu (choices q n) := by
  intro l
  simp only [choices,Set.ofPred_or,Set.ofPred_eq_eq_singleton]
  exact (Set.finite_singleton _).union (Set.finite_singleton _)

def polePay (q n : ℕ) : Pay :=
  (baseRow q).read more spectrum ((n:ℝ)-13) (bonus q)

def demand (q n : ℕ) : ℝ :=
  0.052056*(n:ℝ) - (if q=2 then 0.3741 else 0) - (if q=3 then 0.1696 else 0)

variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {z w x : K} {q n : ℕ} {g : ℝ} {l : Bool}

theorem details (q : ℕ) (l : Bool) {m : ℝ} (hm : 13≤m) :
    0≤wt (baseRow q) more (m-13) l ∧
    Dual24Local.depth q l m=(line (baseRow q) l).contact+(m-13)*(line more l).contact ∧
    Dual24Local.depth q l m-Dual24Local.cost q=
      (line (baseRow q) l).deriv+(m-13)*(line more l).deriv ∧
    0≤Dual24Local.depth q l m ∧
    Dual24Local.depth q l m-Dual24Local.cost q≤Dual24Local.depth q l m := by
  by_cases h₂ : q=2
  · subst q
    cases l <;> norm_num [Dual24Local.depth,Dual24Local.cost,wt,line,baseRow,more] <;>
      repeat' first | apply And.intro | linarith only [hm]
  by_cases h₃ : q=3
  · subst q
    cases l <;> norm_num [Dual24Local.depth,Dual24Local.cost,wt,line,baseRow,more] <;>
      repeat' first | apply And.intro | linarith only [hm]
  cases l <;> norm_num [Dual24Local.depth,Dual24Local.cost,wt,line,baseRow,more,h₂,h₃] <;>
    repeat' first | apply And.intro | linarith only [hm]

theorem pay_read (h : Marked.Joint spectrum j q z w x (choices q n) g)
    (hp : q.Prime) (hn : 13≤n) (hy : Dual24Local.PoleChart j z w x q l n) :
    polePay q n l ≤ g+extra v z w x := by
  have hn' : 13≤(n:ℝ) := by exact_mod_cast hn
  have hh : Test.duo (baseRow q) more spectrum ((n:ℝ)-13) (bonus q)
      .short .long l g (extra v z w x) := by
    have hh' := details q l hn'
    have he : (if l then 0 else bonus q)≤extra v z w x := by
      refine le_trans ?_ hy.2
      cases l <;> simp [bonus,Dual24Local.credit]
    have hw : choices q n l (wt (baseRow q) more ((n:ℝ)-13) l) := Or.inl rfl
    exact Columns.active (a:=baseRow q) (b:=more) (r:=(n:ℝ)-13) (δ:=bonus q)
      (e:=extra v z w x) (l:=l) (h.columns supported) hp supported hy.1 hw
      hh'.1 hh'.2.1 hh'.2.2.1 hh'.2.2.2.1 hh'.2.2.2.2
      he
  have step := Test.duo_bound (a:=baseRow q) (b:=more) (P:=spectrum) (t:=(n:ℝ)-13)
    (δ:=bonus q) (s:=.short) (l:=.long) (j:=l) (g:=g) (e:=extra v z w x) hh
  simpa only [polePay,Test.factor] using step

theorem pay_average (q : ℕ) {n : ℕ} (hn : 13≤n) :
    demand q n ≤ (blend (flat (polePay q n false))+3*blend (flat (polePay q n true)))/4 := by
  have ht : 0≤(n:ℝ)-13 := sub_nonneg.mpr (by exact_mod_cast hn)
  have ha : (baseRow q).s.ok ∧ (baseRow q).l.ok := by
    unfold baseRow
    split
    · exact ⟨by decide +kernel,by decide +kernel⟩
    split <;> exact ⟨by decide +kernel,by decide +kernel⟩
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
        3*value ((baseRow q).l.term spectrum (1/12)) + ((n:ℝ)-13)*0.228)/4 by
    linarith only [hs,hl,hstep,lstep,main]
  by_cases h₂ : q=2
  · subst q
    have s : 1.1127 < value ((baseRow 2).s.term spectrum (3/4)) := twoS
    have l' : 0.0327 < value ((baseRow 2).l.term spectrum (1/12)) := twoL
    norm_num only [demand,bonus,ite_true,show (2:ℕ)≠3 by decide,ite_false]
    linarith only [ht,s,l']
  by_cases h₃ : q=3
  · subst q
    have s : 1.30 < value ((baseRow 3).s.term spectrum (3/4)) := triS
    have l' : 0.1308 < value ((baseRow 3).l.term spectrum (1/12)) := triL
    norm_num only [demand,bonus,ite_true,h₂,ite_false]
    linarith only [ht,s,l']
  have s : 2.049738 < value ((baseRow q).s.term spectrum (3/4)) := by
    rw [baseRow,ite_eq_right h₂,ite_eq_right h₃]
    exact ordS
  have l' : 0.219065 < value ((baseRow q).l.term spectrum (1/12)) := by
    rw [baseRow,ite_eq_right h₂,ite_eq_right h₃]
    exact ordL
  simp only [demand,bonus,h₂,h₃,ite_false]
  linarith only [ht,s,l']

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.pay_read
#print axioms FC.Thirteen.Dual.pay_average
