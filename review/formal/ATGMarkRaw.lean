import ATGMarkRank

/-! Volume for any compatible system of matrix lifts at any rational balanced shift. The central term depends only on the scalar orbit and the trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Local Local.Period FC.Positive Finset Set

variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {v : Val E}
    {q N n : ℕ} {p : Period A q v} {P : Gain.Profile} {z : ℝ}

theorem work_eq (hs : Supported P) (hq : q.Prime) (hz : z∈Ico (1:ℝ) q) (hN : 4≤N)
    (s : Column P q) (u : ℝ) :
    (∑ i∈range (N+1),s.layers z i u/(q:ℝ)^i) = s.work z u := by
  rw [←sum_subset (range_mono (show 3≤N+1 by omega))]
  · simp [Column.work,sum_range_succ]
  intro i _ hi
  have hh : 2 < i := by simp only [Finset.mem_range] at hi;omega
  simp [Column.layers,late hs hq hz hh]

def markBand (P : Gain.Profile) (q N : ℕ) :=
  band q (N+1) (fun z => (Zero.orderAt P z:ℝ))

theorem bill_eq (hs : Supported P) (hq : q.Prime) (hz : z∈Ico (1:ℝ) q) (hN : 4≤N)
    (s : Column P q) (u c : ℝ) :
    (∑ i : Ix N,(orbitContact (prime hq) N).d i*
        ∑ j∈range (marks q N P z i), (s.read z i.val j u+c))=
    lg q*(s.work z u+c*markBand P q N z) := by
  rw [←work_eq hs hq hz hN,markBand,band,mul_sum,←sum_add_distrib,mul_sum,
      ←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [orbitContact,marks,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Column.layers,lg]
  ring

def contactTerm (hq : q.Prime) (N : ℕ) (f : ℝ → ℕ) (z : ℝ) :=
  (orbitContact (prime hq) N).scalar (castOrd (fun i => f ((q:ℝ)^i.val*z)))

def ordinary (hq : q.Prime) (N n : ℕ) (s : Column P q) (c z u : ℝ) :=
  Sym.J n*(lg q*(s.work z u+c*markBand P q N z)-contactTerm hq N (Zero.orderAt P) z/2)+
    Sym.rank n*n^2*contactTerm hq N (Trace.t N) z

namespace Symbol.Display
variable {T : Thick p C} {S : Symbol T} {hv : Eqv v (q:E) 1} {u : ℚ} [IsDomain A]
    (D : S.Display hv u) (hq : q.Prime) (hf : Function.Bijective p.F)
    (hr : Rooted p)

def raw (N n : ℕ) (P : Gain.Profile) (z : ℝ) :=
  (D.family hq hf hr N).powerVolume n (seq (marks q N P z) (N+1)) (traces q N z)

theorem raw_eq {c : ℝ} (hc : Eqv v (T.res S.c) c) (hs : Supported P)
    (hz : z∈Ico (1:ℝ) q) (hN : 4≤N) (hn : Even n) {r : Chart p} {t : Template q}
    (he : S.y=T.ι r.s+T.eps r.D) (ht : r.Represents t) :
    D.raw hq hf hr N n P z=ordinary hq N n (t.column P) c z u := by
  have : IsDomain (Inverted A q) := IsLocalization.Away.isDomain _ (p.prime_ne hv)
  have hm (i : Ix N) : orders (seq (marks q N P z) (N+1)) i≤2*traces q N z i := by
    rw [seq_full]
    exact Trace.majorizes hs hN _
  rw [raw,System.transfer _ _ _ hn hm,seq_full,System.base_eval _ _ _
    (D.charges hq hf hr hc hs hz he ht)]
  exact congrArg (fun u => Sym.J n*(u-contactTerm hq N (Zero.orderAt P) z/2)+
    Sym.rank n*n^2*contactTerm hq N (Trace.t N) z) (bill_eq hs hq hz hN (t.column P) u c)

end Symbol.Display

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Symbol.Display.raw_eq
