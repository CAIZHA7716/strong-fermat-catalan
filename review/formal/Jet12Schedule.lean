import Jet12PQ
import Jet12Fourth

/-! A schedule specifies which weights and test to use. Its validity
is proved, rather than asked of the spectral source. Only two numerical
order conditions enter the common local argument. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12 Local12 Local12.Plan Refined

structure Schedule where
  profile : Gain.Profile
  intervals : List Fees.Interval
  t : ℝ
  weights : ℕ → Bool → ℝ → Prop
  check : ℕ → ℕ → ℕ → PairIdx 6 → Test.Check

def standard (p : Plan) : Schedule where
  profile := PQ.profile p
  intervals := prof p
  t := 1
  weights := menu p
  check := Test.PQ.test p

def quartic (n : ℕ) : Schedule where
  profile := Gain.f
  intervals := Fees.F
  t := 3/2
  weights := fourthMenu n
  check := Test.t4 n

structure Schedule.Valid (r : Schedule) (A B N : ℕ) : Prop where
  fee : FeeBridge.Match r.profile r.intervals
  support : Positive.Supported r.profile
  odd : NoOddSimple A
  large : 1≤r.t
  left : ∀ q, B.factorization q=0 ∨ 4≤B.factorization q
  right : ∀ q, N.factorization q=0 ∨ 4≤N.factorization q
  unit : B.factorization 2=0 → N.factorization 2=0 → 2-(A.factorization 2:ℝ)/2≤r.t
  verify : ∀ {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
      {x z w : K} {q : ℕ} {g e : ℝ}, q.Prime → ∀ i : PairIdx 6,
      Data j r.profile q (B.factorization q) z w x (r.weights (B.factorization q)) g →
      Estimate j z w x r.t q (B.factorization q) (N.factorization q) i.1 e →
      r.check q (B.factorization q) (N.factorization q) i g e

theorem valid_pq {p : Plan} {a B N : ℕ} (hp : Primitive (a^2) B N)
    (hb : Orders (start p) B) (hc : Orders 5 N)
    (hd : p=dyadic → Orders 7 N) (he : eligible p (B.factorization 2)) :
    (standard p).Valid (a^2) B N where
  fee := FeeBridge.plan_match p
  support := Positive.supported_plan p
  odd := NoOddSimple.square a
  large := le_rfl
  left := fun q => (hb q).imp_right ((show 4≤start p from le_trans (by decide) (start_five p)).trans)
  right := fun q => (hc q).imp_right ((show 4≤5 by decide).trans)
  unit := by
    intro hB hC
    have ha := even_left hp hB hC
    have h : 2≤((a^2).factorization 2:ℝ) := by
      exact_mod_cast (show 2≤(a^2).factorization 2 by rw [fac_pow] at ha ⊢;omega)
    change _≤(1:ℝ)
    linarith
  verify := by
    intro K E _ _ v j x z w q g e hq i s h
    exact Data.pq (p:=p) s hq i h (hb q) (hc q) (fun h' => hd h' q)
      (fun hq' => by subst q;exact he)

theorem valid_quartic {n a f d e u y : ℕ} (hn : 6≤n)
    (hp : Factors.Pair n (a^2) f d e u y) :
    (quartic n).Valid ((3-f)*a^2) (max d e) (min d e) where
  fee := FeeBridge.match_f
  support := Positive.supported_f
  odd := NoOddSimple.quartic a hp.gcdCase
  large := by change (1:ℝ)≤3/2;norm_num
  left := by
    intro q
    have h := (Quartic.split_orders hp q).1
    unfold Quartic.WideOrder at h
    omega
  right := by
    intro q
    have h := (Quartic.split_orders hp q).2
    unfold Quartic.WideOrder at h
    omega
  unit := by
    intro hB hN
    have ha := even_left (Uniform.ordered hp.prim).1 hB hN
    have h : 1≤(((3-f)*a^2).factorization 2:ℝ) := by exact_mod_cast ha
    change _≤(3:ℝ)/2
    linarith
  verify := by
    intro K E _ _ v j x z w q g e hq i s h
    obtain ⟨hb,hc⟩ := Quartic.split_orders hp q
    exact Data.fourth (n:=n) s hq i h hn hb hc

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.valid_pq
#print axioms FC.Fibre.Project12.valid_quartic
