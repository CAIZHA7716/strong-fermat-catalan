import ArchSix
import Cubic

/-! The other real six-point application. The measured terms are the
larger and smaller factors, and the cubic input is their difference.
We keep the archimedean contribution unrounded until the last step. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre
open Real FC.Uniform Cubic Refined Factors

theorem local_transfer {ι : Type} [Fintype ι] [Nonempty ι] {B C : ℕ}
    {H fee : ℝ} {lower : ℕ → ℕ → ℕ → ℝ}
    (s : Family B C ι H fee)
    (h : ∀ q ∈ s.S, ∀ v ∈ s.above q,
      (Fintype.card ι : ℝ)*lower q (B.factorization q) (C.factorization q)
      ≤ ∑ i, score s i q v) :
    Nonempty (Estimate B C lower (H+fee)) :=
  ⟨⟨s.S,s.left,s.right,s.two,s.three,mean s,global s,fun q hq => local_le s hq _ (h q hq)⟩⟩

theorem capD {x z : ℝ} (hx : 0≤x) (hx3 : x^3≤1/2)
    (hz : 0<z) (e : z^3=4-2*x^3+3*x^2*z) :
    log z/2 < 0.313 := by
  have hx' : x≤0.794 := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤0.794) (by decide : (3:ℕ)≠0)
    linarith
  have hz' : z≤187/100 := by
    by_contra! h
    have h₁ : 0<z^2+(187/100)*z+(187/100)^2-3*x^2 := by nlinarith
    have h₂ : 0≤3*(187/100)*(0.794+x)-2*(0.794^2+0.794*x+x^2) := by nlinarith
    have h₃ := mul_pos (sub_pos.mpr h) h₁
    have h₄ := mul_nonneg (sub_nonneg.mpr hx') h₂
    linarith only [e,h₃,h₄]
  have h := log_frac_lt (a:=187) (b:=100) (n:=196) (k:=177)
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,log_le_log hz hz',log_two_lt_d9]

theorem heightD {A B C : ℕ} (hp : Primitive A B C) (hB : B=A+C) (ha : A<C) :
    outer6 B C ≤ ht A B C/6+0.313+log 3/4 := by
  obtain ⟨x,z,hs,he⟩ := surface6 (prim12 hp) (Or.inr hB.symm)
  obtain ⟨hx,_,hk,hz,e⟩ := hs
  have hm : mx B A C=B := by unfold mx;omega
  have hm' : mx A B C=B := by unfold mx;omega
  rw [hm] at hk
  have hb : 0<(B:ℝ) := by exact_mod_cast hp.2.1
  have hA : 2*(A:ℝ)≤B := by exact_mod_cast (show 2*A≤B by omega)
  have hx3 : x^3≤1/2 := (mul_le_mul_iff_left₀ hb).mp (by linarith only [hk,hA])
  rw [he]
  unfold arch6 ht
  rw [hm,hm']
  linarith only [capD hx hx3 hz e]

def lowerD (q b c : ℕ) :=
  rateD 0.12199 0.29349 b + rateD 0.05112 0.107545 c -
    (if q=2 then (1:ℝ)/39 else 0) - (if q=3 then (7:ℝ)/78 else 0)

/-- The local estimates for D are bounds on the average over six marks. -/
def GivenD (B C : ℕ) :=
  ∃ s : Family B C (Fin 6) (outer6 B C) (Fees.fee Fees.D),
    ∀ q ∈ s.S, ∀ v ∈ s.above q,
    6*lowerD q (B.factorization q) (C.factorization q) ≤ ∑ i, score s i q v

theorem dihedral {A B C : ℕ} (hp : Primitive A B C) (hB : B=A+C) (ha : A<C)
    (d : GivenD B C) : Nonempty (Dihedral A B C) := by
  obtain ⟨s,h⟩ := d
  obtain ⟨r⟩ := local_transfer (lower:=lowerD) s (by simpa only [Fintype.card_fin,Nat.cast_ofNat] using h)
  refine ⟨⟨r.S,r.supportB,r.supportC,r.two,r.three,r.gain,?_,?_⟩⟩
  · exact r.globalBound.trans (add_le_add_left (heightD hp hB ha) _)
  · intro q hq
    have he := r.clusters q hq
    unfold lowerD at he
    linarith only [he]

def OuterD := ∀ z g d e u v, Pair 5 (z^3) g d e u v →
    2*((3-g)*z^3) < mx ((3-g)*z^3) d e →
    Hyp 5 g ((3-g)*z^3) d e → max d e = (3-g)*z^3 + min d e →
    (3-g)*z^3 < min d e → All6 → GivenD (max d e) (min d e)

theorem sourceD (s : OuterD) : SourceD := by
  intro z g d e u v hp hm ho hB ha hall
  exact dihedral (ordered hp.prim).1 hB ha (s z g d e u v hp hm ho hB ha hall)

end FC.Fibre
#print axioms FC.Fibre.heightD
#print axioms FC.Fibre.sourceD
