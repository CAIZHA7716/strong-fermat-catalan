import ModelBridge
import Quartic

/-! Reuse one complex twelve-point equation in the split quartic case.
The measured dyadic order can drop by two. At b=4 retain the full
contact; for b≥5 read at contact b/2−1. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Fibre.Fourth
open Gain Refined Factors Mark FC.Quartic FC.Uniform Local12.Plan

def base : Duo := ⟨⟨3/2,1/2,0.465⟩,⟨3/2,1/2,0.269⟩⟩
def first : Duo := ⟨⟨2,1,0.835⟩,⟨2,1,0.537⟩⟩
def other : Duo := ⟨⟨7/2,5/2,1.618⟩,⟨7/2,5/2,1.229⟩⟩
def ram : Duo := ⟨⟨2,1,0.835⟩,⟨3,2,1.037⟩⟩

def wants2 (b c : ℕ) : Pay :=
  if b=0 then flat (-Local24.loss2 (h₂ c))
  else if b=4 then PQ.run six first 0
  else PQ.run six base ((b:ℝ)-5)

def wantsOdd (n q b : ℕ) : Pay :=
  let t := (b:ℝ)-depth n
  if n=6 then
    if q=3 then PQ.run six (PQ.ram six) t (1/2) else PQ.run six (PQ.init six) t
  else if q=3 then PQ.run six ram t (1/2) else PQ.run six other t

def wants (n q b c : ℕ) : Pay :=
  if q=2 then wants2 b c
  else if b=0 then flat (if q=3 then -Local24.loss3 (1/2) else 0)
  else wantsOdd n q b

theorem first_bound : avg (short f 2 1 0.835) (long f 2 1 0.537) ≤
    blend (PQ.run six first 0) := by
  have h := PQ.apply_row six first 0 (t:=0) le_rfl (by decide +kernel) (by decide +kernel)
  simpa only [zero_mul,add_zero,PQ.base,Duo.rate,zero_add,avg,short,long,Row.term,
    first,PQ.profile] using h

theorem regular (a : Duo) (h₀ : a.s.ok) (h₁ : a.l.ok) {t : ℝ} (ht : 0≤t) :
    avg (short f a.s.contact a.s.deriv a.s.wt) (long f a.l.contact a.l.deriv a.l.wt) +
      t*increment ≤ blend (PQ.run six a t) :=
  Duo.regular (a:=a) (b:=PQ.delta six) (P:=f) h₀ h₁
    (by decide +kernel) (by decide +kernel) (by norm_num [Gain.Admissible,f]) (by decide +kernel) ht

theorem ramified (a : Duo) (h₀ : a.s.ok) (h₁ : a.l.ok) {t : ℝ} (ht : 0≤t) :
    at3 (short f a.s.contact a.s.deriv a.s.wt) (long f a.l.contact a.l.deriv a.l.wt) +
      t*increment ≤ blend (PQ.run six a t (1/2)) :=
  Duo.ramified (a:=a) (b:=PQ.delta six) (P:=f) h₀ h₁
    (by decide +kernel) (by decide +kernel) (by norm_num [Gain.Admissible,f]) (by decide +kernel) ht

theorem two_bound {b c n : ℕ} (hn : 6≤n) (hb : WideOrder n 2 b) :
    two b c ≤ blend (wants2 b c) := by
  unfold two wants2
  split
  · simp only [blend_flat,le_refl]
  split
  · exact first_bound
  · have h5 : 5≤b := by unfold WideOrder at hb;omega
    exact regular base (by decide +kernel) (by decide +kernel)
      (sub_nonneg.mpr (by exact_mod_cast h5))

theorem odd_bound {q b n : ℕ} (hn : 6≤n) (hb : n≤b) :
    oddStart n q+((b:ℝ)-depth n)*increment ≤ blend (wantsOdd n q b) := by
  have hd : depth n≤b := by unfold depth;split <;> omega
  have ht : 0≤(b:ℝ)-depth n := sub_nonneg.mpr (by exact_mod_cast hd)
  unfold oddStart wantsOdd
  dsimp only
  split
  · split
    · exact ramified (PQ.ram six) (by decide +kernel) (by decide +kernel) ht
    · exact regular (PQ.init six) (by decide +kernel) (by decide +kernel) ht
  split
  · exact ramified ram (by decide +kernel) (by decide +kernel) ht
  · exact regular other (by decide +kernel) (by decide +kernel) ht

theorem all_bound {n q b c : ℕ} (hn : 6≤n) (hb : WideOrder n q b) :
    FC.Quartic.lower n q b c ≤ blend (wants n q b c) := by
  unfold FC.Quartic.lower wants
  split
  · subst q;exact two_bound hn hb
  split
  · simp
  · exact odd_bound hn (by unfold WideOrder at hb;omega)

def Source := ∀ (n z g d e u v : ℕ), 6≤n → Pair n (z^2) g d e u v →
    ∀ (j : ℚ) (U : ℂ), Ratio12 ((3-g)*z^2) (max d e) (min d e) j →
    fiber12 U j → (∀ (ζ V : ℂ), standard ζ → fiber12 V j → ¬RationalPoint ζ V) →
    Realized (max d e) (min d e) (outer12 (min d e) U) (Fees.fee Fees.F)
      (fun q b c => pairPay 6 (wants n q b c))

theorem read (s : Source) : FC.Quartic.Source := by
  intro n z g d e u v hn hp hall
  have h := (ordered hp.prim).1
  obtain ⟨j,hj⟩ := choose12 h
  obtain ⟨U,hu⟩ := root12 j
  obtain ⟨Z,hZ,eq⟩ := surface12 h (model12 h hj hu)
  have he := s n z g d e u v hn hp j U hj hu (fun ζ V hζ hv => hall ζ V j hζ hv hj.1)
  rw [eq] at he
  refine ⟨Z,hZ,assemble he ?_⟩
  intro q _
  rw [sum_pair]
  exact mul_le_mul_of_nonneg_left (all_bound hn (split_orders hp q).1) (by positivity)

end FC.Fibre.Fourth
#print axioms FC.Fibre.Fourth.read
