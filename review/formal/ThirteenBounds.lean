import ThirteenApply
import ThirteenEnd
import Arch13

/-! The 24-point comparison for odd c in the large-ratio range.
All local losses are charged to the original counts of valuations.
A prime dividing c once is charged even if it is 3 or 13. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Thirteen
open Jet Fibre Fibre.Project24 Refined Real

def required (q b c : ℕ) :=
  0.048494*(b:ℝ) - (if c=13 then κ else 0) -
    (if q=2 then -0.008 else 0) - (if q=3 then 0.245 else 0)

variable {a b c B N q : ℕ} {K E : Type} [Field K] [CharZero K] [Field E] {t : ℤ}

def Inputs (v : View K E q t N) (B : ℕ) (G : Quad → ℝ) :=
  ∀ i : Quad, Joint v.j q v.z v.w (v.X i.1 i.2) (menu (B.factorization q)) (G i)

def Charge (v : View K E q t N) (B : ℕ) (G : Quad → ℝ) :=
  24*required q (B.factorization q) (N.factorization q) ≤
    ∑ i, (G i + v.adjust i)

def LocalProof :=
  ∀ {K E : Type} [Field K] [CharZero K] [Field E] {q a b c : ℕ} {t : ℤ},
    ∀ (v : View K E q t (c^13)) {G : Quad → ℝ}, q.Prime →
    Primitive (a^2) (b^3) (c^13) → ¬2∣c →
    t.natAbs=b^3 → (((c^13:ℕ):ℤ)-t).natAbs=a^2 → Paired v.X →
    Inputs v (b^3) G → Charge v (b^3) G

theorem Spectra.budget (localProof : LocalProof)
    {s : System K t (b^3) (c^13)} (h : Spectra s)
    (hp : Primitive (a^2) (b^3) (c^13)) (hc : ¬2∣c)
    (ht : t.natAbs=b^3) (he : (((c^13:ℕ):ℤ)-t).natAbs=a^2)
    (hall : All24 t (c^13)) (hj : 50000*c^13≤b^3) :
    Budget (b^3) (c^13) := by
  let gain := fun i => FeeBridge.perUnit u (s.raw i)
  let height := fun i => s.arch i-total s.p (s.row i)
  have hr := h.restricted hp ht he hall
  have hf := Infinity24.finite_sum s.p s.row s.adjust
    (fun q hq l hl => (s.row_identity hp ht (order_ge le_rfl c) q (s.p.prime q hq) l hl).le)
  have h₂ : (c^13).factorization 2=0 := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hc,mul_zero]
  simp only [h₂,Mahler.credit,ite_true,mul_zero,zero_mul,sub_zero] at hf
  have heightSum : (∑ i, height i)+(∑ i,total s.p (s.adjust i)) ≤
      (Fintype.card Quad:ℝ)*upper (b^3) := by
    have hs := Infinity24.combined13 hp.2.2.1 (hj.trans_eq ht.symm)
      s.pair s.roots s.emb s.embeddings s.weight s.nonneg s.mass
      (fun i => total s.p (s.row i)) (fun i => total s.p (s.adjust i)) hf
    rw [ht] at hs
    exact hs
  let f : Family (b^3) (c^13) Quad (upper (b^3)) (Fees.fee layers) :=
    FeeBridge.family match_u s.p gain s.adjust height (fun i => FeeBridge.raw_atPlaces match_u (hr i))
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
    exact localProof v (G:=fun i => gain i q l) hq' hp hc ht he s.pairs cols
  unfold required at h₁
  linarith only [h₁]

theorem from_local (localProof : LocalProof) (h : ATG.Geometric)
    (hp : Primitive (a^2) (b^3) (c^13)) (hc : ¬2∣c) : c<2^35 := by
  apply bound_of_budget h.read hp
  intro hj
  obtain ⟨t,ht,he,hall⟩ := signed24 hp
  obtain ⟨L,s,hs⟩ := system (b^3) (c^13) h t
  exact hs.budget localProof hp hc ht he hall hj

end FC.Thirteen
#print axioms FC.Thirteen.Spectra.budget
#print axioms FC.Thirteen.from_local
