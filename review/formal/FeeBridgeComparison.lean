import FeeBridge

/-! Normalization at a single, constant mark. The comparison itself is
an explicit premise. The sign majorization, the mass and all costs are
derived here. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set Fees

structure Match (P : Gain.Profile) (L : List Interval) : Prop where
  list : rev P=L
  good : Good L
  sorted : Sorted L
  pos : 0<(Gain.mass P:ℝ)

def Compared (P : Gain.Profile) (A H : ℝ) : Prop :=
  ∃ η : ℝ × ℝ → ℝ, Measurable η ∧ (∀ z ∈ quad, |η z|≤1) ∧
    A-charges (rev P)/2 ≤
      R (rev P)*H+(CP (rev P)+signedReflection (rev P) η)/2

variable {P : Gain.Profile} {L : List Interval} {A H : ℝ}

theorem Match.reversed (m : Match P L) : Good (rev P) := m.list.symm ▸ m.good

theorem normalize (hg : Good (rev P)) (hp : 0<(Gain.mass P:ℝ))
    (hc : Compared P A H) : A/(Gain.mass P:ℝ) ≤ H+cost P := by
  obtain ⟨η,hm,hb,hc⟩ := hc
  have hu := sign_le hg η hm hb
  have hr := total_eq P hg
  rw [← hr] at hp ⊢
  rw [cost,exactCost]
  field_simp
  linarith only [hu,hc]

theorem normalize_fee (m : Match P L) (hc : Compared P A H) :
    A/(Gain.mass P:ℝ) ≤ H+fee L := by
  rw [← cost_eq m.list m.good m.sorted]
  exact normalize m.reversed m.pos hc

theorem match_f : Match Gain.f F :=
  ⟨rev_f,good_f.1,good_f.2,by norm_num [Gain.mass,Gain.f]⟩
theorem normalize_f (hc : Compared Gain.f A H) :
    A/(Gain.mass Gain.f:ℝ) ≤ H+fee F := normalize_fee match_f hc

theorem match_f2 : Match Local6.f2 F2 :=
  ⟨rev_f2,good_f2.1,good_f2.2,by norm_num [Gain.mass,Local6.f2]⟩
theorem normalize_f2 (hc : Compared Local6.f2 A H) :
    A/(Gain.mass Local6.f2:ℝ) ≤ H+fee F2 := normalize_fee match_f2 hc

theorem match_f3 : Match Gain.f3 F3 :=
  ⟨rev_f3,good_f3.1,good_f3.2,by norm_num [Gain.mass,Gain.f3]⟩
theorem normalize_f3 (hc : Compared Gain.f3 A H) :
    A/(Gain.mass Gain.f3:ℝ) ≤ H+fee F3 := normalize_fee match_f3 hc

theorem match_d4 : Match Gain.d4 D4 :=
  ⟨rev_d4,good_d4.1,good_d4.2,by norm_num [Gain.mass,Gain.d4]⟩
theorem normalize_d4 (hc : Compared Gain.d4 A H) :
    A/(Gain.mass Gain.d4:ℝ) ≤ H+fee D4 := normalize_fee match_d4 hc

theorem match_d5 : Match Gain.d5 D :=
  ⟨rev_d5,good_d5.1,good_d5.2,by norm_num [Gain.mass,Gain.d5]⟩
theorem normalize_d5 (hc : Compared Gain.d5 A H) :
    A/(Gain.mass Gain.d5:ℝ) ≤ H+fee D := normalize_fee match_d5 hc

theorem match_w : Match Gain.w W :=
  ⟨rev_w,good_w.1,good_w.2,by norm_num [Gain.mass,Gain.w]⟩
theorem normalize_w (hc : Compared Gain.w A H) :
    A/(Gain.mass Gain.w:ℝ) ≤ H+fee W := normalize_fee match_w hc

end FC.FeeBridge
#print axioms FC.FeeBridge.normalize_fee
#print axioms FC.FeeBridge.normalize_d5
#print axioms FC.FeeBridge.normalize_w
