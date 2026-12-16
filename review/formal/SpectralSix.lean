import XJetChoiceBase
import SixJets

/-! One actual six-cover mark suffices. Both the complex metric and
the lower bounds at finite places hold at this mark individually.
A constant family feeds the existing six-index averaging lemma. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.Six
open Jet
variable {K : Type} [Field K] {a B C b c n q : ℕ}

def menu (C q : ℕ) : Choice.Menu :=
  fun l u => l=false ∧ m q C≠0 ∧ u=weight q C

theorem finite_menu (C q : ℕ) : Choice.FiniteMenu (menu C q) := by
  intro l
  exact (Set.finite_singleton (weight q C)).subset (fun _ h => h.2.2)

def Root.sidesAt (r : Root K a C) : Spectral.EisenRows K Unit :=
  ⟨r.z,fun _ => r.L,fun _ => r.R,r.hz⟩

def OnRoot (s : Spectral.PlacesData K C B) (r : Root K a C) : Prop :=
  r.sidesAt.source s Local6.f2 (menu C) (fun _ => False)

def Realization (a B C : ℕ) : Prop :=
  ∃ (L : Subfield ℂ) (s : Spectral.PlacesData L C B) (r : Root L a C), OnRoot s r

def Source : Prop := ∀ a b c n : ℕ, 17≤n → Input a (b^3) (c^n) → b^3<c^n →
  Realization a (b^3) (c^n)

variable [CharZero K]

theorem Root.right_ne (r : Root K a C) (hp : Input a B C) : r.R≠0 := by
  have hB : (B:K)≠0 := by exact_mod_cast hp.hp.2.1.ne'
  have hY : r.Y≠0 := by
    intro h
    rcases r.product hp with hh|hh
    · rw [h,mul_zero] at hh;exact hB hh.symm
    · rw [h,mul_zero] at hh;exact neg_ne_zero.mpr hB hh.symm
  intro h
  exact hY (show (a:K)-r.y=0 by rw [← r.hr,h,zero_pow (by decide : 3≠0)])

theorem Source.toJets (src : Source) : JetSource := by
  intro a b c n hn hp hb
  obtain ⟨L,s,r,sp⟩ := src a b c n hn hp hb
  obtain ⟨raw,loc,comp⟩ := r.sidesAt.picks s Local6.f2 (menu (c^n)) (fun _ => False)
    (fun _ => r.right_ne hp) Positive.supported_f2 (finite_menu _) sp
  let u : System L a (b^3) (c^n) :=
    ⟨fun _ => r,s.p,s.v,s.normalized,s.positive,s.embeddings,s.emb,s.weight,
      s.nonneg,s.mass,fun _ => raw ()⟩
  refine ⟨L,u,?_,?_⟩
  · intro i q hq l hl
    obtain ⟨E,inst,j,h⟩ := loc q hq l hl
    refine ⟨E,inst,j,?_⟩
    have cols := (h ()).1
    rw [Root.Reading]
    split
    · exact cols.zero
    next hc =>
      have hs : q∈s.p.S := by
        by_contra ho
        exact hc (u.at_zero hp hq ho).2.1
      have hm : 17≤m q (c^n) := by simpa only [Nat.cast_ofNat] using m_ge hn hc
      obtain ⟨_,_,hc₀,_,hw⟩ := active_data hm
      intro y hy hv
      exact cols.pos false y _ hy (hv.down hc₀) hw
        (by rw [Spectral.menuAt,ite_eq_left hs]; exact ⟨rfl,hc,rfl⟩)
  · intro i hi
    have h := comp () hi
    unfold Spectral.EisenRows.whole at h
    have he := Spectral.sum_of_support (p:=u.p) (f:=u.adjust i)
      (fun _ hq ho l hl => u.outside_row hp i hq ho l hl)
    rw [System.height,← he]
    exact h

end FC.Fibre.Six
#print axioms FC.Fibre.Six.Source.toJets
