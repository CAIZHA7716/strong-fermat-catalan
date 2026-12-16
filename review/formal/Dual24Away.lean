import Dual24Local
import HeightSum24Full

/-! The dual mark has integral value and integral first coefficient
at every place outside the chosen support, including q dividing a. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Thirteen.Dual
open Jet Fibre Refined Real

open Dual24Local
variable {K : Type} [Field K] [CharZero K] {a B N : ℕ} {t : ℤ} {x : K}
    {p : Places B N} {v : ℕ → ℕ → Val K}

theorem filled (hb : 0<B) (hc : 0<N) (ha : 0<a) (ht : t.natAbs=B)
    (heq : ((N:ℤ)-t).natAbs=a^2) (f : fiber (t:K) (N:K) x)
    (nv : ∀ q : ℕ, q.Prime → ∀ i∈p.above q, Normal (v q i) q) :
    Tail.Filled p v x := by
  intro q hq hs l hl
  obtain ⟨h₂,h₃,hB,hC⟩ := Tail.away p hb hc hq hs
  have hv := nv q hq l hl
  have s := good_scale hv h₂ h₃
  obtain ⟨hf,hX⟩ := from_fiber hc f
  have hj := ratio_val hv hb hc ht
  rw [hB,hC,Nat.cast_zero,sub_zero] at hj
  have hw := fibre_unit s hf hj le_rfl
  have hu := hw.unit_root (by decide)
  have hh : Eqv (v q l) ((parameter x)^2-1) 0 ∧ Eqv (v q l) (9-(parameter x)^2) 0 := by
    simpa using (good_orders s hf hj le_rfl)
  obtain ⟨hm,hp⟩ := sign_shallow hh.1 s.two (by norm_num)
  have hx : Eqv (v q l) (x^3) 0 := by
    rw [fraction hX hp.ne]
    exact (hm.div hp).shift (by norm_num)
  refine ⟨s,(hx.unit_root (by decide)).ge,?_⟩
  intro E _ j
  have he := eta_ratio j hv hq h₂ hc hC ha heq hu.ne hf
  have hd : Reg j (parameter x) 0 := (eta_implicit hu hh.2 he).reg hu le_rfl (by simp)
  simpa only [neg_zero] using (odd_unit s hX hh.1 hd).1

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.filled
