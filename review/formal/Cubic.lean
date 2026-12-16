import Quartic
import SumComparison

/-! Comparison for the two cubic splits. Explicitly distinguish order one
in A and order two in the fourth-power factor. In particular the estimates
which assume all positive orders are >=3 are never applied to these. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FC.Cubic
open Refined Factors FC.Uniform Real

def CubeOrder (g q a : ℕ) : Prop :=
  ∃ k : ℕ, a=(if g=1 ∧ q=2 then 1 else 0)+3*k

theorem cube_order {z g : ℕ} (hg : g=1 ∨ g=2) (hz : 0<(3-g)*z^3) (q : ℕ) :
    CubeOrder g q (((3-g)*z^3).factorization q) := by
  have hz0 : z≠0 := by intro h;simp [h] at hz
  rw [Nat.factorization_mul (by omega : 3-g≠0) (pow_ne_zero 3 hz0),
    Finsupp.add_apply,fac_pow,fac_small (by omega : 3-g=1 ∨ 3-g=2)]
  refine ⟨z.factorization q,?_⟩
  split_ifs <;> omega

def Hyp (m g A d e : ℕ) :=
  (∀ q, CubeOrder g q (A.factorization q) ∧ Quartic.WideOrder m q (d.factorization q)
    ∧ Quartic.WideOrder m q (e.factorization q)) ∧
  (g=2 → (m=4 → 2 ∣ d.factorization 2 ∧ 2 ∣ e.factorization 2 ∧ 2≤d.factorization 2) ∧
    (m=5 → d.factorization 2=3 ∨ 8≤d.factorization 2))

theorem hyp {m z g d e u v : ℕ} (hp : Pair m (z^3) g d e u v) :
    Hyp m g ((3-g)*z^3) d e := by
  constructor
  · intro q
    exact ⟨cube_order hp.gcdCase hp.prim.1 q,
      Quartic.split_order hp.gcdCase hp.prim.2.1 hp.dpow q,
      Quartic.split_order (n:=m) (u:=v) (Or.inl rfl : 1=1 ∨ (1:ℕ)=2) hp.prim.2.2.1
        (by simpa using hp.epow) q⟩
  · intro h
    subst g
    have he := congrArg (fun a : ℕ => a.factorization 2) hp.dpow
    simp only [Nat.factorization_mul (by decide : (2:ℕ)^2≠0) hp.prim.2.1.ne',
      Finsupp.add_apply,fac_pow,fac_small (Or.inr rfl : (2:ℕ)=1 ∨ 2=2),and_self,ite_true] at he
    rw [hp.epow,fac_pow]
    constructor
    · rintro rfl;omega
    · rintro rfl;omega

def twoX (m a : ℕ) : ℝ :=
  if a=1 then 1/12 - Local24.loss2 (3/2)
  else if a=0 then (if m=4 then -Local24.loss2 1 else -(7/24))
  else 0.10729*a - (3*0.10729-1/6)

def lowerX (m q a _b : ℕ) : ℝ :=
  if q=2 then twoX m a
  else if q=3 then 0.10729*a - 5/36
  else if a=0 then 0 else 3*0.10009+((a:ℝ)-3)*0.1162675

theorem localX {m g q a b : ℕ} (ha : CubeOrder g q a) :
    (0.10009:ℝ)*a ≤ lowerX m q a b + (if q=2 then twoFee m g else 0)
      + (if q=3 then 5/36 else 0) := by
  obtain ⟨k,hk⟩ := ha
  have ha0 := Nat.cast_nonneg (α:=ℝ) a
  by_cases h2 : q=2
  · subst q
    by_cases h1 : a=1
    · have hg : g=1 := by split at hk <;> omega
      norm_num [lowerX,twoX,h1,hg,twoFee,Local24.loss2]
    by_cases hz : a=0
    · rw [hz]
      norm_num [lowerX,twoX,twoFee,Local24.loss2]
      split_ifs <;> norm_num
    have h3 : (3:ℝ)≤a := by exact_mod_cast (show 3≤a by split at hk <;> omega)
    norm_num [lowerX,twoX,h1,hz,twoFee]
    split_ifs <;> linarith only [h3]
  by_cases hh : q=3
  · subst q;norm_num [lowerX];linarith only [ha0]
  by_cases hz : a=0
  · norm_num [lowerX,h2,hh,hz]
  have h3 : (3:ℝ)≤a := by exact_mod_cast (show 3≤a by split at hk <;> omega)
  simp only [lowerX,h2,hh,hz,ite_false,add_zero]
  linarith only [h3]

def XComp (m A d e : ℕ) := Nonempty (Estimate A d (lowerX m)
  (ht A d e/12 + 0.368 + log 3/4 + Fees.fee Fees.F))

def SourceX := ∀ m z g d e u v, (m=4 ∨ m=5) → Pair m (z^3) g d e u v →
  (m=4 → d+e=(3-g)*z^3) → mx ((3-g)*z^3) d e ≤ 2*((3-g)*z^3) →
  Hyp m g ((3-g)*z^3) d e → XComp m ((3-g)*z^3) d e

theorem readX (src : SourceX) (m z g d e u v : ℕ)
    (hm : m=4 ∨ m=5) (hp : Pair m (z^3) g d e u v)
    (he : m=4 → d+e=(3-g)*z^3) (hb : mx ((3-g)*z^3) d e ≤ 2*((3-g)*z^3)) :
    Xdata m g ((3-g)*z^3) d e := by
  obtain ⟨s⟩ := src _ _ _ _ _ _ _ hm hp he hb (hyp hp)
  refine ⟨⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,?_,?_⟩⟩
  · linarith only [s.globalBound,Fees.costF]
  · intro q hq
    have hl := localX (m:=m) (b:=d.factorization q) ((hyp hp).1 q).1
    simp only [ite_self,add_zero]
    linarith only [hl,s.clusters q hq]

def SourceD := ∀ z g d e u v, Pair 5 (z^3) g d e u v →
    2*((3-g)*z^3) < mx ((3-g)*z^3) d e →
    Hyp 5 g ((3-g)*z^3) d e → max d e = (3-g)*z^3 + min d e →
    (3-g)*z^3 < min d e → All6 →
    Nonempty (Dihedral ((3-g)*z^3) (max d e) (min d e))

theorem readD (src : SourceD) (z g d e u v : ℕ) (hp : Pair 5 (z^3) g d e u v)
    (hb : 2*((3-g)*z^3) < mx ((3-g)*z^3) d e) :
    Nonempty (Dihedral ((3-g)*z^3) (max d e) (min d e)) := by
  have h := hp.prim.2.2.2.2.2.2
  unfold mx at hb
  exact src _ _ _ _ _ _ hp hb (hyp hp) (by omega) (by omega)
    (fun _ _ _ hζ hr he => Mark.nonrat6 hζ hr he)

end FC.Cubic

namespace FC.Refined

structure Sources46 : Prop where
  fourth : Quartic.Source
  octic : Sums.Source8
  xcover : Cubic.SourceX
  dcover : Cubic.SourceD
  gaussian : Sums.SourceG

theorem geometry46 (src : Sources46) : FC.Uniform.Geometry where
  quartic := Quartic.read src.fourth
  eight := Sums.read8 src.octic
  xcover := Cubic.readX src.xcover
  dcover := Cubic.readD src.dcover
  gaussian := Sums.readG src.gaussian

end FC.Refined
#print axioms FC.Refined.geometry46
