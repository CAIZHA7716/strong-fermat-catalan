import Local12
import Refined23
import WideHeight

/-! Reduce the 12-point hypotheses to the geometric bounds for the
individual prime clusters. No rate, cutoff, exception or choice of plans
appears as a premise of the resulting theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FC.Refined
open Real Mark Local12 Local12.Plan

def All12 (B C : ℕ) :=
  ∀ (ζ U : ℂ) (j : ℚ), standard ζ → fiber12 U j → |j|=(B:ℚ)/C → ¬RationalPoint ζ U

theorem all12 {A B C : ℕ} (h : Primitive A B C) (hbc : C≤B) : All12 B C := by
  intro ζ U j hζ hf hj
  apply nonrat12 hζ hf
  rw [hj]
  have hc := h.2.2.1
  rw [le_div_iff₀ (by positivity : (0:ℚ)<C),one_mul]
  exact_mod_cast hbc

theorem reverse12 {A B C : ℕ} (h : Primitive A B C) :
    Exceptional C ∨ All12 C B := by
  by_cases he : Exceptional C
  · exact Or.inl he
  right
  intro ζ U j hζ hf hj hp
  exact he (reverse_exception h.2.1 h.2.2.1 h.2.2.2.2.2.1 hζ hf hj hp)

def Orders (k B : ℕ) := ∀ l, B.factorization l=0 ∨ k ≤ B.factorization l

def Amount12 (p : Plan) (A B C : ℕ) (z : ℝ) :=
  ht A B C/12 + log z/2 + log 3/4 + Fees.fee (prof p)

def D12 (p : Plan) (A B C : ℕ) :=
  ∃ z, Surface (τ A B C) z ∧
    Nonempty (Estimate B C (localGain p) (Amount12 p A B C z))

/-- The 12-point comparison after the classification of the root clusters.
The minimum order 7 on C for the dyadic plan is essential. -/
def SourcesPQ : Prop := ∀ (p : Plan) (x B C : ℕ), Primitive (x^2) B C →
  Orders (start p) B → Orders 5 C → (p=dyadic → Orders 7 C) →
  eligible p (B.factorization 2) → All12 B C → D12 p (x^2) B C

theorem read12 {p : Plan} {A B C : ℕ}
    (b : Orders (start p) B) (c : Orders 5 C) (he : eligible p (B.factorization 2))
    (h : D12 p A B C) : Data12 A B C (rate p) (μ p) (L₂ p) (L₃ p) (cost p) := by
  obtain ⟨z,hz,⟨s⟩⟩ := h
  refine ⟨z,hz,⟨⟨s.S,s.supportB,s.supportC,s.two,s.three,s.gain,?_,?_⟩⟩⟩
  · apply s.globalBound.trans
    exact add_le_add_right (fees p) _
  · intro q hq
    have hl := local_bound (q:=q) p (b q) (c q) (fun h2 => by subst q;exact he)
    unfold mu at hl
    linarith only [hl,s.clusters q hq]

theorem use12 (src : SourcesPQ) {p : Plan} {x y z i j : ℕ}
    (hp : Primitive (x^2) (y^i) (z^j))
    (hi : start p ≤ i) (hj : 5≤j) (hd : p=dyadic → 7≤j)
    (he : eligible p ((y^i).factorization 2)) (ha : All12 (y^i) (z^j)) :
    Data12 (x^2) (y^i) (z^j) (rate p) (μ p) (L₂ p) (L₃ p) (cost p) := by
  have hb : Orders (start p) (y^i) := order_ge hi y
  have hc : Orders 5 (z^j) := order_ge hj z
  exact read12 hb hc he (src _ _ _ _ hp hb hc (fun h => order_ge (hd h) z) he ha)

theorem use5 (src : SourcesPQ) {x y z q : ℕ} (hq : 7≤q)
    (hp : Primitive (x^2) (y^5) (z^q)) (ha : All12 (y^5) (z^q)) :
    Fdata (x^2) (y^5) (z^q) 0.09274 := by
  by_cases h : (y^5).factorization 2=5
  · exact use12 (p:=dyadic) src hp le_rfl (by omega) (fun _ => hq) h ha
  · exact use12 (p:=five) src hp le_rfl (by omega) (fun _ => hq) h ha

theorem geometryPQ (src : SourcesPQ) : LooseGeometryPQ where
  big := by
    intro x y z p q hp hq hm h
    unfold LooseF
    rw [show (0.10:ℝ)=0.10000 by norm_num]
    exact use12 (p:=six) src h hp (by omega) (by simp) trivial (all12 h hm)
  five := by
    intro x y z q hq hm h
    exact use5 src hq h (all12 h hm)
  nine := by
    intro x y z q hq hm h
    exact use12 (p:=nine) src (prim23 h) hq le_rfl (by simp) trivial (all12 (prim23 h) hm)
  seven := by
    intro x y z q hq _ hm h
    refine ⟨use12 (p:=seven) src (prim23 h) hq le_rfl (by simp) trivial
      (all12 (prim23 h) hm),?_⟩
    exact (reverse12 (prim23 h)).imp_right (use5 src hq h)

end FC.Refined
#print axioms FC.Refined.geometryPQ
