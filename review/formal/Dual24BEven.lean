import Dual24BEvenLocal
import Dual24Comparison
import Dual24BArch

/-! The signed B cover with the sharper archimedean bound. The
deducted row content is returned to the local adjustment before
averaging. Thus the same ledger applies for even and odd c. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Thirteen.Dual
open Jet Fibre Fibre.Project24 Refined Real
variable {K : Type} [Field K] [CharZero K] {t : ℤ} {a b c B C : ℕ}

def plus (s : System K t B C) (i : Quad) (q l : ℕ) :=
  s.adjust i q l + rebate q C

theorem finite_plus (s : System K t (b^3) (c^13)) (hp : Primitive (a^2) (b^3) (c^13))
    (ht : t.natAbs=b^3) :
    (∑ i, total s.p (plus s i))-(∑ i, total s.p (s.row i)) ≤ lg (c^13) := by
  refine (Infinity24.aggregate s.p s.row (plus s)
    (fun q => ((c^13).factorization q:ℝ)) ?_).trans_eq (log_factor_sum s.p.right)
  intro q hq l hl
  have he := s.row_identity hp ht (order_ge le_rfl c) q (s.p.prime q hq) l hl
  simp only [plus,show ∀ x y z : ℝ, x+y-z=x-z+y by intros;ring,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (Fintype.card Quad:ℝ)=24 by simp [Quad,PairIdx],he]
  unfold rebate
  split <;> linarith

theorem budget {s : System K t (b^3) (c^13)} (h : Spectra s)
    (hp : Primitive (a^2) (b^3) (c^13))
    (ht : t.natAbs=b^3) (he : (((c^13:ℕ):ℤ)-t).natAbs=a^2)
    (hall : All24 t (c^13)) (hj : 300000000000*c^13≤b^3) :
    bEstimate (b^3) (c^13) := by
  let gain := fun i => FeeBridge.perUnit u (s.raw i)
  let height := fun i => s.arch i-total s.p (s.row i)
  have hr := h.restricted hp ht he hall
  have heightSum : (∑ i, height i)+(∑ i,total s.p (plus s i)) ≤
      (Fintype.card Quad:ℝ)*bTop (b^3) := by
    have hs := Infinity24.Distant.combined13Sharp hp.2.2.1 (hj.trans_eq ht.symm)
      s.pair s.roots s.emb s.embeddings s.weight s.nonneg s.mass
      (fun i => total s.p (s.row i)) (fun i => total s.p (plus s i)) (finite_plus s hp ht)
    rw [ht] at hs
    exact hs
  let f : Family (b^3) (c^13) Quad (bTop (b^3)) (Fees.fee layers) :=
    FeeBridge.family match_u s.p gain (plus s) height (fun i => FeeBridge.raw_atPlaces match_u (hr i))
      heightSum
  refine ⟨⟨f.S,f.left,f.right,f.two,f.three,mean f,global f,?_⟩⟩
  intro q hq
  have hq' := f.prime q hq
  have h₁ : required q ((b^3).factorization q) ((c^13).factorization q) ≤ mean f q := by
    apply local_le f hq
    intro l hl
    obtain ⟨E,inst,j,cols⟩ := h.1 q hq l hl
    let v : View K E q t (c^13) := ⟨s.v q l,s.normalized q hq' l hl,j,s.z,s.w,s.pair,s.W,s.X,s.roots⟩
    rw [show (Fintype.card Quad:ℝ)=24 by simp [Quad,PairIdx]]
    exact local_all v (G:=fun i => gain i q l) hq' hp ht he s.pairs cols
  unfold required at h₁
  linarith only [h₁]

theorem b_estimate (h : ATG.Geometric) (hp : Primitive (a^2) (b^3) (c^13))
    (hj : 300000000000*c^13≤b^3) : bEstimate (b^3) (c^13) := by
  obtain ⟨t,ht,he,hall⟩ := signed24 hp
  obtain ⟨L,s,hs⟩ := system (b^3) (c^13) h t
  exact budget hs hp ht he hall hj

end FC.Thirteen.Dual
#print axioms FC.Thirteen.Dual.finite_plus
#print axioms FC.Thirteen.Dual.b_estimate
