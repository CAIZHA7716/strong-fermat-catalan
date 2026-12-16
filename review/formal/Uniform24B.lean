import Uniform24Pole
import Uniform24C

/-! Uniform comparison on the B side. Each local slope loss is paid
from log N, even without an exponent or a squarefree part. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
namespace FC.Thirteen.Dual.Uniform
open Jet Fibre Refined Real

variable {K : Type} [Field K] [CharZero K] {a b c N n : ℕ} {t : ℤ}

open Project24
variable {A B C : ℕ}

def Upper (B N : ℕ) := Nonempty (Ledger B N 1 0.048494 0 (-0.008) 0.245
  (bTop B + Fees.fee layers + ρ * lg N))

theorem finite_plus (deep : Deep N) (s : System K t (b^3) (N)) (hp : Primitive (a^2) (b^3) (N))
    (ht : t.natAbs=b^3) :
    (∑ i, total s.p (plus s i))-(∑ i, total s.p (s.row i)) ≤ lg (N) := by
  refine (Infinity24.aggregate s.p s.row (plus s)
    (fun q => ((N).factorization q:ℝ)) ?_).trans_eq (log_factor_sum s.p.right)
  intro q hq l hl
  have he := s.row_identity hp ht deep q (s.p.prime q hq) l hl
  simp only [plus,show ∀ x y z : ℝ, x+y-z=x-z+y by intros;ring,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (Fintype.card Quad:ℝ)=24 by simp [Quad,PairIdx],he]
  unfold rebate
  split <;> linarith

theorem budget (deep : Deep N) {s : System K t (b^3) (N)} (h : Spectra s)
    (hp : Primitive (a^2) (b^3) (N))
    (ht : t.natAbs=b^3) (he : (((N:ℕ):ℤ)-t).natAbs=a^2)
    (hall : All24 t (N)) (hj : 300000000000*N≤b^3) :
    Upper (b^3) (N) := by
  let gain := fun i => FeeBridge.perUnit u (s.raw i)
  let height := fun i => s.arch i-total s.p (s.row i)
  have hr := h.restricted hp ht he hall
  have heightSum : (∑ i, height i)+(∑ i,total s.p (plus s i)) ≤
      (Fintype.card Quad:ℝ)*bTop (b^3) := by
    have hs := Infinity24.Distant.combined13Sharp hp.2.2.1 (hj.trans_eq ht.symm)
      s.pair s.roots s.emb s.embeddings s.weight s.nonneg s.mass
      (fun i => total s.p (s.row i)) (fun i => total s.p (plus s i)) (finite_plus deep s hp ht)
    rw [ht] at hs
    exact hs
  let f : Family (b^3) (N) Quad (bTop (b^3)) (Fees.fee layers) :=
    FeeBridge.family match_u s.p gain (plus s) height (fun i => FeeBridge.raw_atPlaces match_u (hr i))
      heightSum
  refine ⟨⟨f.S,f.left,f.right,f.two,f.three,
    fun q => mean f q + ρ*(N.factorization q:ℝ),?_,?_⟩⟩
  · simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,
      log_factor_sum f.right]
    exact add_le_add_left (global f) _
  intro q hq
  have hq' := f.prime q hq
  have h₁ : need q ((b^3).factorization q) ((N).factorization q) ≤ mean f q := by
    apply local_le f hq
    intro l hl
    obtain ⟨E,inst,j,cols⟩ := h.1 q hq l hl
    let v : View K E q t (N) := ⟨s.v q l,s.normalized q hq' l hl,j,s.z,s.w,s.pair,s.W,s.X,s.roots⟩
    rw [show (Fintype.card Quad:ℝ)=24 by simp [Quad,PairIdx]]
    exact local_all deep v (G:=fun i => gain i q l) hq' hp ht he s.pairs cols
  unfold need required at h₁
  simp only [ite_self,add_zero]
  norm_num only [show (0:ℕ)≠13 by decide,ite_false,sub_zero] at h₁
  linarith only [h₁]

theorem b_estimate (deep : Deep N) (h : ATG.Geometric) (hp : Primitive (a^2) (b^3) (N))
    (hj : 300000000000*N≤b^3) : Upper (b^3) (N) := by
  obtain ⟨t,ht,he,hall⟩ := signed24 hp
  obtain ⟨L,s,hs⟩ := system (b^3) (N) h t
  exact budget deep hs hp ht he hall hj


theorem contradict (hh : 288*log 2 ≤ ht A B C) (hc : cEstimate A B C 0.007)
    (hb : ht A B C ≤ lg B + 1/50000) (hu : Upper B C) : False := by
  obtain ⟨s⟩ := hu
  have hx := s.combine (by decide)
  rw [bTop,Fees.l6,ratio.2.2,zero_mul] at hx
  unfold cEstimate at hc
  linarith only [hh,hc,hb,hx,cost_u,log_three_lt_d9,log_two_gt_d9,log_two_lt_d9]

theorem bound (hp : Primitive A B C) (hC : bothC A B C)
    (hB : 300000000000*C≤B → Upper B C) :
    Box 288 A B C ∧ C < 2^260 := by
  have h : ht A B C < 288*log 2 := by
    by_contra! hh
    obtain ⟨hj,hb,hc⟩ := force_ratio hp hh hC
    exact contradict hh hc hb (hB hj)
  refine ⟨ht_bound hp (by norm_num only [Nat.cast_ofNat];exact h),small_power hp.2.2.1 ?_⟩
  have h₀ := hC.1
  unfold cEstimate at h₀
  norm_num only [Nat.cast_ofNat]
  linarith only [h,h₀,log_two_gt_d9]


theorem nonexceptional (h : ATG.Geometric) (deep : Deep N) (hp : Primitive (a^2) (b^3) N) :
    (a^2+N=b^3 ∧ Shape N) ∨ (Box 288 (a^2) (b^3) N ∧ N < 2^260) :=
  (c_estimate deep h hp).imp_right fun hc => bound hp hc (b_estimate deep h hp)

end FC.Thirteen.Dual.Uniform
#print axioms FC.Thirteen.Dual.Uniform.nonexceptional
