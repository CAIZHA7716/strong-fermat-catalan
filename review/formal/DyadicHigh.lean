import JetCentres
import FourRoots

/-! One computation for all dyadic valuations of the cube ≥ 6.
The two possible depths differ only if m>6. In that case the
exceptional root is counted by evaluating the polynomial at 1. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {W J T : K} {d m : ℝ}

theorem deep_two_orders (s : Scale v 1 0) (hf : Poles.fibre W J)
    (hj : Eqv v J m) (hm : m=6 ∨ 9≤m) :
    ∃ r t, Eqv v (W-1) r ∧ Eqv v (9-W) t ∧
      (r=3 ∨ r=m-3) ∧ (t=3 ∨ 4≤t) := by
  have hp : 0≤m := by rcases hm with h|h <;> linarith
  obtain ⟨r,t,hr,ht,he,hs⟩ := centre_data s hf hj (fibre_unit s hf hj hp)
  refine ⟨r,t,hr,ht,?_⟩
  rcases hs with h|h|h <;> rcases hm with h'|h' <;>
    constructor <;> first | left;linarith | right;linarith

variable [CharZero K]

theorem deep_two (s : Scale v 1 0) (r : RationalLaw j)
    (hf : Poles.fibre W J) (hj : Eqv v J m) (hm : m=6 ∨ 9≤m)
    (hl : Log j J (-1)) : Log j (W-1) (-1) := by
  obtain ⟨u,t,hu,ht,h₁,h₂⟩ := deep_two_orders s hf hj hm
  have h8 : Log j 8 (-1) := by simpa only [Rat.cast_ofNat] using r 8 (by norm_num)
  have h64 : Log j 64 (-1) := by simpa only [Rat.cast_ofNat] using r 64 (by norm_num)
  obtain ⟨hx,hy⟩ := centre_val s hu ht
  have hx' : u-3*1=0 ∨ 1≤u-3*1 := by
    rcases h₁ with h|h <;> rcases hm with h'|h' <;> first | left;linarith | right;linarith
  have hy' : t-3*1=0 ∨ 1≤t-3*1 := by rcases h₂ with h|h <;> [left;right] <;> linarith
  have h := centre_log s hx hx' hy hy' (hj.div s.c64).ne
    (hl.div h64 hj.ne s.c64.ne (by norm_num)) h8 (centre_equation hf)
  exact recover_gap r h hu.ne

theorem gap_sign {a b : ℝ} (s : Scale v a b) (r : RationalLaw j)
    (h : Eqv v (T^2-1) d) (hd : 2*a<d) (hl : Log j (T^2-1) (-1)) :
    (Eqv v (T-1) (d-a) ∧ Log j (T-1) (-1)) ∨
    (Eqv v ((-T)-1) (d-a) ∧ Log j ((-T)-1) (-1)) := by
  rcases sign_deep h s.two hd with hh|hh
  · exact Or.inl ⟨hh.1,close_sign s r hd hl hh.1⟩
  have he : Eqv v (-T-1) (d-a) := by rw [show -T-1= -(T+1) by ring];exact hh.2.neg
  exact Or.inr ⟨he,close_sign s r hd (by rw [neg_sq];exact hl) he⟩

end FC.Jet
#print axioms FC.Jet.deep_two
#print axioms FC.Jet.gap_sign
