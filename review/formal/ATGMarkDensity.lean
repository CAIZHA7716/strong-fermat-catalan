import ATGMarkOrdinary

/-! Continuous extension of the actual symmetric-power volumes to all balanced shifts, and their weighted integrals. The quantity is independent of the choice of lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Local FC.Positive FeeBridge MeasureTheory Set

variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {v : Val E}
    {q N n : ℕ} {p : Period A q v} {P : Gain.Profile} {z w : ℝ}

namespace Symbol
variable {T : Thick p C} [IsDomain A] {S : Symbol T} {hv : Eqv v (q:E) 1}
    (D : ∀ u : ℚ,S.Display hv u) (hq : q.Prime) (hf : Function.Bijective p.F)
    (hr : Rooted p)

def density (N n : ℕ) (P : Gain.Profile) (z : ℝ) :=
  prolong (fun u => (D u).raw hq hf hr N n P z)

theorem density_eq {c : ℝ} (hc : Eqv v (T.res S.c) c) (hs : Supported P)
    (hz : z∈Ico (1:ℝ) q) (hN : 4≤N) (hn : Even n) {r : Chart p} {t : Template q}
    (he : S.y=T.ι r.s+T.eps r.D) (ht : r.Represents t) :
    density D hq hf hr N n P z=ordinary hq N n (t.column P) c z := by
  apply prolong.unique
  · unfold ordinary
    have hw := (t.column P).work_cont hz
    fun_prop
  exact fun u => ((D u).raw_eq hq hf hr hc hs hz hN hn he ht).symm

theorem density_eval {c : ℝ} (hc : Eqv v (T.res S.c) c) (hs : Supported P)
    (hw : 0≤w) (hN : 4≤N) (hn : Even n) {r : Chart p} {t : Template q}
    (he : S.y=T.ι r.s+T.eps r.D) (ht : r.Represents t) :
    Evaluates (μq q) (fun z => density D hq hf hr N n P z (z*w/lg q)/z^2)
      (block q N n P t c w) := by
  apply eval_congr (ordinary_eval hs hq hw hN n t c) _ rfl
  intro z hz
  rw [density_eq D hq hf hr hc hs hz hN hn he ht]

def average (S : Symbol T) (hv : Eqv v (q:E) 1) (hq : q.Prime) (hf : Function.Bijective p.F)
    (hr : Rooted p) (N n : ℕ) (P : Gain.Profile) (w : ℝ) :=
  ∫ z, density (fun u => S.display hv u hf) hq hf hr N n P z (z*w/lg q)/z^2 ∂μq q

theorem average_eq {c : ℝ} (hc : Eqv v (T.res S.c) c) (hs : Supported P)
    (hw : 0≤w) (hN : 4≤N) (hn : Even n) {r : Chart p} {t : Template q}
    (he : S.y=T.ι r.s+T.eps r.D) (ht : r.Represents t) :
    S.average hv hq hf hr N n P w=block q N n P t c w :=
  (density_eval (fun u => S.display hv u hf) hq hf hr hc hs hw hN hn he ht).2
end Symbol

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Symbol.density_eq
#print axioms FC.Fibre.ATG.H.Power.Symbol.average_eq
