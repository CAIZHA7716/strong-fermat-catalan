import ATGMarkSymbol
import ATGLocalValueSet

/-! Compare the actual divided residuals with the rank-two chart minima. Earlier vanishing conditions and both signs of the rational shift are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Local Local.Period FC.Positive Localized Set

variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {v : Val E}
    {q N : ℕ} {p : Period A q v} {P : Gain.Profile} {z : ℝ}

def marks (q N : ℕ) (P : Gain.Profile) (z : ℝ) (i : Ix N) :=
  Zero.orderAt P ((q:ℝ)^i.val*z)
def traces (q N : ℕ) (z : ℝ) (i : Ix N) := Trace.t N ((q:ℝ)^i.val*z)

theorem late (hs : Supported P) (hq : q.Prime) (hz : z∈Ico (1:ℝ) q)
    {k : ℕ} (h : 2<k) : Zero.orderAt P ((q:ℝ)^k*z)=0 := by
  have hh := absent_slot hs (by exact_mod_cast hq.two_le : (2:ℝ)≤q)
    hz (k:=(k:ℤ)) (by omega)
  simpa only [zpow_natCast] using hh

namespace Symbol.Display
variable {T : Thick p C} {S : Symbol T} {hv : Eqv v (q:E) 1} {u : ℚ} [IsDomain A]
    (D : S.Display hv u) (hq : q.Prime) (hf : Function.Bijective p.F)
    (hr : Rooted p)

theorem prior_iff (hs : Supported P) {i : Ix N} (hi : i.val≤2) (z : ℝ) (b : Vec 1 A) :
    (∀ r : Ix N,r.val< i.val → (place T hq hv hf r.val).π^(marks q N P z r) ∣
      output (place T hq hv hf r.val) (D.M r.val) (1 : Ix 1) b) ↔
    ∀ r : ℕ,r< i.val → 0<arity (pattern P q z) r →
      T.cut (T.shifted S.y (u/2) (-(u/2)) (b 1) (b 0) r) (arity (pattern P q z) r) := by
  constructor
  · intro r0 r h hl
    have he := r0 ⟨r,h.trans i.isLt⟩ h
    rw [arity_eq _ _ _ (by omega)] at hl ⊢
    rw [←T.scaled_cut S.unit,←D.reduce hq hf,←cut_iff _ _ _ _ _ hl
      (layers_le_two hs.sorted _)]
    exact he
  intro ha r h
  by_cases hr : 0<marks q N P z r
  · have he := ha r.val h
    rw [arity_eq _ _ _ (by omega)] at he
    unfold marks at hr
    rw [marks,cut_iff _ _ _ _ _ hr (layers_le_two hs.sorted _),D.reduce hq hf,T.scaled_cut S.unit]
    exact he hr
  rw [show marks q N P z r=0 by omega,pow_zero]
  exact one_dvd _

theorem values_iff {c x : ℝ} (hc : Eqv v (T.res S.c) c) (hs : Supported P)
    {i : Ix N} (hi : i.val≤2) (z : ℝ) {j : ℕ} (hj : j<2) :
    x∈(D.family hq hf hr N).localValues (marks q N P z) i j ↔
    x-c∈T.rawValues S.y (pattern P q z) i.val j (u/2) (-(u/2)) := by
  rw [System.closed_values]
  unfold family
  simp only [D.prior_iff hq hf hs hi,read_iff _ _ _ _ i.val hj,D.reduce hq hf,
    T.scaled_read hc]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b 1,b 0,h⟩
  rintro ⟨a,b,h⟩
  exact ⟨![b,a],h⟩

theorem charges {c : ℝ} (hc : Eqv v (T.res S.c) c) (hs : Supported P)
    (hz : z∈Ico (1:ℝ) q) {r : Chart p} {t : Template q}
    (he : S.y=T.ι r.s+T.eps r.D) (ht : r.Represents t) :
    (D.family hq hf hr N).Charges (marks q N P z)
      (fun i j => (t.column P).read z i.val j u+c) := by
  intro i j hj
  have hi : i.val≤2 := by
    by_contra h
    have := late hs hq hz (k:=i.val) (by omega)
    unfold marks at hj
    omega
  have hj' : j<arity (pattern P q z) i.val := by rw [arity_eq _ _ _ hi];exact hj
  have hj₂ : j<2 := hj.trans_le (layers_le_two hs.sorted _)
  have m := Thick.raw_least he ht _ (pattern_mem hs.sorted _ _) _ hi j hj' (u/2) (-(u/2))
  dsimp only
  rw [Template.rat,Template.shift,ite_eq_left ⟨hi,hj'⟩,balanced]
  constructor
  · rw [D.values_iff hq hf hr hc hs hi z hj₂,add_sub_cancel_right]
    exact m.1
  intro x hx
  rw [D.values_iff hq hf hr hc hs hi z hj₂] at hx
  exact le_sub_iff_add_le.mp (m.2 hx)

end Symbol.Display

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Symbol.Display.charges
