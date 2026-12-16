import CubicArch
import ShortD

/-! Apply the two-root estimate to the actual normalized magnitudes
of the three integers. Bounds at a place on X are statements about
the sum over twelve marks, and are kept in that form. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.X
open Real Cubic Factors Refined

def Shape (a b c z w : ℝ) :=
  Root (2*(√b+√c)) (b+c+√((b+c)^2-a^2)) z ∧
  Root (2*(√b+√c)) (b+c-√((b+c)^2-a^2)) w

theorem swap {a b c z w : ℝ} (h : Shape a b c z w) : Shape a c b z w := by
  unfold Shape
  rw [add_comm c b,add_comm (√c) (√b)]
  exact h

theorem branch {a c z w : ℝ} (ha : 0≤a) (hc : 0≤c) (hs : a+c=1)
    (h : Shape a 1 c z w) : z*w ≤ (2087/1000)^2 := by
  have hr := Real.sqrt_nonneg c
  have hr' : √c≤1 := by
    have h1 := Real.sqrt_le_sqrt (by linarith : c≤1)
    simpa using h1
  have hd : √((1+c)^2-a^2)=2*√c := by
    have hh : (1+c)^2-a^2=(2*√c)^2 := by
      rw [show a=1-c by linarith,mul_pow,Real.sq_sqrt hc]
      ring
    rw [hh,Real.sqrt_sq (by positivity)]
  unfold Shape at h
  rw [hd,Real.sqrt_one,show 1+c+2*√c=(1+√c)^2 by nlinarith [Real.sq_sqrt hc],
    show 1+c-2*√c=(1-√c)^2 by nlinarith [Real.sq_sqrt hc]] at h
  exact opposite hr hr' h.1 h.2

theorem normalized {a b c z w : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hs : a+b+c=2) (hm : a=1 ∨ b=1 ∨ c=1) (h : Shape a b c z w) :
    (log z+log w)/4 < 0.368 := by
  apply log_product h.1.1 h.2.1
  rcases hm with rfl|rfl|rfl
  · have h1 : b+c=1 := by linarith
    unfold Shape at h
    rw [h1,sub_self,Real.sqrt_zero,add_zero,sub_zero] at h
    exact same_sign hb hc h1 h.1 h.2
  · exact branch ha hc (by linarith) h
  · exact branch ha hb (by linarith) (swap h)

def Projection (A B C : ℕ) (z w : ℝ) :=
  let M : ℝ := mx A B C
  Shape (A/M) (B/M) (C/M) z w

theorem from_values {A B C : ℕ} {z w : ℝ} (hp : Primitive A B C)
    (h : Projection A B C z w) :
    (log z+log w)/4 < 0.368 := by
  have hm : 0<(mx A B C : ℝ) := by exact_mod_cast mxpos hp
  apply normalized _ _ _ _ _ h
  · positivity
  · positivity
  · positivity
  · rw [← add_div,← add_div,perimeter hp,mul_div_cancel_right₀ _ hm.ne']
  · have eq : A=mx A B C ∨ B=mx A B C ∨ C=mx A B C := by unfold mx;omega
    simp only [div_eq_one_iff_eq hm.ne',Nat.cast_inj]
    exact eq

def arch (A B C : ℕ) (z w : ℝ) := ht A B C/12+(log z+log w)/4+log 3/4

def Given (m A d e : ℕ) :=
  ∃ z w, Projection A d e z w ∧
    ∃ s : Family A d (Fin 12) (arch A d e z w) (Fees.fee Fees.F),
    ∀ q ∈ s.S, ∀ v ∈ s.above q,
    12*lowerX m q (A.factorization q) (d.factorization q) ≤ ∑ i, score s i q v

theorem to_comp {m A d e : ℕ} (hp : Primitive A d e) (h : Given m A d e) :
    XComp m A d e := by
  obtain ⟨z,w,hz,s,hs⟩ := h
  obtain ⟨r⟩ := local_transfer (lower:=lowerX m) s
    (by simpa only [Fintype.card_fin,Nat.cast_ofNat] using hs)
  refine ⟨⟨r.S,r.supportB,r.supportC,r.two,r.three,r.gain,?_,r.clusters⟩⟩
  have hh := r.globalBound
  unfold arch at hh
  linarith only [from_values hp hz,hh]

def Source := ∀ m z g d e u v, (m=4 ∨ m=5) → Pair m (z^3) g d e u v →
    (m=4 → d+e=(3-g)*z^3) → mx ((3-g)*z^3) d e ≤ 2*((3-g)*z^3) →
    Hyp m g ((3-g)*z^3) d e → Given m ((3-g)*z^3) d e

theorem read (s : Source) : SourceX := by
  intro m z g d e u v hm hp he hM hh
  exact to_comp hp.prim (s m z g d e u v hm hp he hM hh)

end FC.Fibre.X
#print axioms FC.Fibre.X.from_values
#print axioms FC.Fibre.X.read
