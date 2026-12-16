import ATGMarkSquare

/-! The joint volume is defined from the original list by computing the image and the minimum at each independent row of the embedding matrix. Integrate after giving the real shifts their continuous meaning. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet MeasureTheory Set FeeBridge Joint Local Local.Period

variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {v : Val E}
    {q N n : ℕ} {p : Period A q v} {P : Gain.Profile} {z w : ℝ}

namespace Symbol
variable {x : ℝ} {e : ℕ}
variable {T : Thick p C} [IsDomain A] {S : Symbol T} {hv : Eqv v (q:E) 1}
    (D : ∀ u : ℚ,S.Display hv u) (hq : q.Prime) (hf : Function.Bijective p.F)
    (hr : Rooted p) (b : Change A (Inverted A q) v e x)

def rawTotal (N n : ℕ) (P : Gain.Profile) (z : ℝ) (u : ℚ) :=
  let l := seq (marks q N P z) (N+1)
  b.total Set.univ (((D u).family hq hf hr N).allProgram n l (commonLayers n l (traces q N z)))

theorem rawTotal_eq (N n : ℕ) (P : Gain.Profile) (z : ℝ) (u : ℚ) :
    rawTotal D hq hf hr b N n P z u =
    e*(D u).raw hq hf hr N n P z + lg q*x*band q (N+1) (moment N n P) z := by
  have : IsDomain (Inverted A q) := IsLocalization.Away.isDomain _ (p.prime_ne hv)
  dsimp only [rawTotal,Display.raw,System.powerVolume]
  rw [all_eq,common_eq,seq_full,band,←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [debt,Display.family,orbitContact,moment,marks,traces,extra,lg]
  ring

def jointDensity (N n : ℕ) (P : Gain.Profile) (z : ℝ) :=
  FC.Positive.prolong (rawTotal D hq hf hr b N n P z)

theorem jointDensity_eq {c : ℝ} (hc : Eqv v (T.res S.c) c) (hs : FC.Positive.Supported P)
    (hz : z∈Ico (1:ℝ) q) (hN : 4≤N) (hn : Even n) {r : Chart p} {t : FC.Positive.Template q}
    (he : S.y=T.ι r.s+T.eps r.D) (ht : r.Represents t) :
    jointDensity D hq hf hr b N n P z =
      fun u => e*ordinary hq N n (t.column P) c z u+lg q*x*band q (N+1) (moment N n P) z := by
  apply FC.Positive.prolong.unique
  · unfold ordinary
    have hw := (t.column P).work_cont hz
    fun_prop
  intro u
  rw [rawTotal_eq,(D u).raw_eq hq hf hr hc hs hz hN hn he ht]

theorem jointDensity_eval (G : Grid P N) (b : Change A (Inverted A q) v G.e x)
    {c : ℝ} (hc : Eqv v (T.res S.c) c) (hs : FC.Positive.Supported P)
    (hw : 0≤w) (hN : 4≤N) (hn : Even n) {r : Chart p} {t : FC.Positive.Template q}
    (he : S.y=T.ι r.s+T.eps r.D) (ht : r.Represents t) :
    Evaluates (μq q) (fun z => jointDensity D hq hf hr b N n P z (z*w/lg q)/z^2)
      (G.e*block q N n P t c w + lg q*x*(G.symSquare n/G.e)) := by
  apply eval_congr (add_eval (scale_eval (G.e:ℝ) (ordinary_eval hs hq hw hN n t c))
    (scale_eval (lg q*x) (moment_eval G hs hq hN n))) _ rfl
  intro z hz
  rw [jointDensity_eq D hq hf hr b hc hs hz hN hn he ht]
  ring

def jointAverage (S : Symbol T) (hv : Eqv v (q:E) 1) (hq : q.Prime)
    (hf : Function.Bijective p.F) (hr : Rooted p) (b : Change A (Inverted A q) v e x)
    (N n : ℕ) (P : Gain.Profile) (w : ℝ) :=
  ∫ z,jointDensity (fun u => S.display hv u hf) hq hf hr b N n P z (z*w/lg q)/z^2 ∂μq q
end Symbol

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Symbol.rawTotal_eq
#print axioms FC.Fibre.ATG.H.Power.Symbol.jointDensity_eval
