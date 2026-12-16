import Joint13Transport
import Joint13Patterns

/-! Four bands at the dyadic place. The same derivative controls
both upper slots. All inequalities still hold on the closed range
c/4 ≤ x ≤ c/2, including the two contact boundaries. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Thirteen
open Jet Fibre.ATG.Local FC.Positive

structure Window (c d x : ℝ) : Prop where
  x0 : 0≤x
  low : c/4≤x
  high : 2*x≤c
  half : 1/2≤d
  sum : 3/2≤c+d
  cap : c≤1

namespace Window
variable {c d x δ a b m n s : ℝ} (w : Window c d x)

include w in
theorem four_slots (hd : -d≤δ) (hl : min x δ≤a+b)
    (hf : upper 2 c δ x≤m) (hs : min (2*x) (δ+e₂ 2 (δ-x))≤n+x) :
    1-3*d/2≤a+b+(m+n)/2 := by
  obtain ⟨hx,ht,hc,hh,hcd,hcap⟩ := w
  have hy : 0≤eY 2 (δ-x) := by unfold eY; positivity
  have hz : 0≤e₂ 2 (δ-x) := by unfold e₂; positivity
  unfold upper at hf
  rcases le_total δ (x-1/2) with hδ|hδ
  · have he : e₂ 2 (δ-x)=1 := by
      rw [e₂,max_eq_right (by linarith : 0≤ -(δ-x)),min_eq_left (by linarith)]
    rw [he] at hs hf
    have hl' : -d≤a+b := (le_min (by linarith) hd).trans hl
    have hf' : 1+x≤m := by
      rcases min_le_iff.mp (sub_le_iff_le_add.mp hf) with hj|hj <;> linarith
    have hs' : 1-d≤n+x := (le_min (by linarith) (by linarith)).trans hs
    linarith only [hl',hf',hs']
  have h₂ : 2*(x-δ)≤e₂ 2 (δ-x) := by
    apply le_min (by linarith)
    linarith [le_max_right 0 (-(δ-x))]
  have hf' : c-x≤m := by
    apply le_trans _ hf
    rw [show 2*x/2=x by ring,sub_le_sub_iff_right]
    apply le_min <;> linarith
  have hs' : x≤n+x := (le_min (by linarith) (by linarith)).trans hs
  rcases le_total δ 0 with h₀|h₀
  · have hl' : x-1/2≤a+b := (le_min (by linarith) hδ).trans hl
    have hp : 2*x≤n+x := (le_min le_rfl (by linarith)).trans hs
    linarith only [hl',hf',hp,ht,hh,hcd]
  have hl' : 0≤a+b := (le_min hx h₀).trans hl
  linarith only [hl',hf',hs',hc,hh,hcd]

include w in
theorem triple (hd : -d≤δ) (hl : x≤a+x/2)
    (hp : 2*x+min c (1+δ)≤m+x+(n+x)) (hs : upper 2 c δ (2*x)≤s) :
    (1-d)/2+(1+c)/4 ≤ a+(m+n)/2+s/4 := by
  obtain ⟨hx,ht,hc,hh,hcd,hcap⟩ := w
  have hy : 0≤eY 2 (δ-2*x) := by unfold eY; positivity
  have hz : 0≤e₂ 2 (δ-2*x) := by unfold e₂; positivity
  unfold upper at hs
  rcases le_total δ (2*x-1/2) with hδ|hδ
  · have he : e₂ 2 (δ-2*x)=1 := by
      rw [e₂,max_eq_right (by linarith : 0≤ -(δ-2*x)),min_eq_left (by linarith)]
    rw [he] at hs
    have hu : 1-d≤min c (1+δ) := le_min (by linarith) (by linarith)
    rcases min_le_iff.mp (sub_le_iff_le_add.mp hs) with h|h <;> linarith
  have hu : 3/2-d≤min c (1+δ) := le_min (by linarith) (by linarith)
  rcases min_le_iff.mp (sub_le_iff_le_add.mp hs) with h|h <;> linarith

end Window

namespace Zone
variable {A E : Type} [CommRing A] [Field E] [IsDomain A]
    {v : Val E} {p : Period A 2 v} {r : Chart p} {x : ℚ}
    {c d : ℝ} {t : Template 2}
    (h : Zone r x c) (ht : r.Represents t) (hd : Ge v r.D (-d))
    (w : Window c d x)

include h ht hd w in
theorem dyadic121 :
    (1-d)/2+(1+c)/4 ≤ score t (1,2,1) x := by
  have hm : (1,2,1)∈patterns := by decide
  obtain ⟨δ,he,hδ⟩ := fixed_exists hd c
  have hl := h.low ht hm (by decide)
  have hp := h.pair ht hm (by decide) rfl he.le
  have hs := h.top ht hm rfl (by decide) he
  norm_num [score,Finset.sum_range_succ,full] at hl hp hs ⊢
  apply w.triple hδ hl _ hs
  linarith only [hp]

include h ht hd w in
theorem dyadic120 :
    (1-d+(x:ℝ))/2 ≤ score t (1,2,0) x := by
  have hm : (1,2,0)∈patterns := by decide
  have hl := h.low ht hm (by decide)
  have hp := h.pair ht hm (by decide) rfl hd
  norm_num [score,Finset.sum_range_succ,full] at hl hp ⊢
  have hu := w.sum
  have hh : 1-d≤min c (1+ -d) := le_min (by linarith) (by linarith)
  linarith only [hl,hp,hh]

include h ht hd w in
theorem dyadic220 :
    1-3*d/2 ≤ score t (2,2,0) x := by
  have hm : (2,2,0)∈patterns := by decide
  obtain ⟨δ,he,hδ⟩ := fixed_exists hd c
  have hl := h.low_two ht hm rfl he.le
  have hf := h.first_two ht hm rfl (by decide) he
  have hs := h.second_two ht hm rfl rfl he
  norm_num [score,Finset.sum_range_succ,full] at hf hs ⊢
  exact sub_le_iff_le_add.mp (w.four_slots hδ hl hf (min_le_iff.mpr hs))

include h ht hd w in
theorem dyadic210 :
    1/2-d+(x:ℝ)/2 ≤ score t (2,1,0) x := by
  have hm : (2,1,0)∈patterns := by decide
  have hl := h.bound_210 ht hm rfl (by decide) hd
  norm_num [score,Finset.sum_range_succ,pairJ] at hl ⊢
  obtain ⟨hx,ht,hc,hh,hcd,hcap⟩ := w
  rcases hl with hj|hj|hj|hj <;> linarith

end Zone
end FC.Thirteen
#print axioms FC.Thirteen.Zone.dyadic121
#print axioms FC.Thirteen.Zone.dyadic120
#print axioms FC.Thirteen.Zone.dyadic220
#print axioms FC.Thirteen.Zone.dyadic210
