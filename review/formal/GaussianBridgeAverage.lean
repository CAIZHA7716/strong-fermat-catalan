import GaussianBridgeContact
import Fibre

/-! Averaging over places. Conjugation permutes the places above each
rational prime, preserving their weights. No single place is required
to split its gain between two flags. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.Gauss
open Finset

structure System (K : Type) [Field K] (x y z : ℕ) where
  p : Places (y^5) (z^6)
  f : Frame K x z
  v : ℕ → ℕ → Val K
  atPrime : ∀ q∈p.S, ∀ t∈p.above q, At (v q t) q
  σ : ℕ → ℕ → ℕ
  closed : ∀ q∈p.S, ∀ t∈p.above q, σ q t ∈ p.above q
  involutive : ∀ q∈p.S, ∀ t∈p.above q, σ q (σ q t)=t
  sameWeight : ∀ q∈p.S, ∀ t∈p.above q, p.weight q (σ q t)=p.weight q t
  conjugation : ∀ q∈p.S, ∀ t∈p.above q, ∀ a b : ℕ,
    v q (σ q t) ((a:K)+f.ι*b) = v q t ((a:K)-f.ι*b)

variable {K : Type} [Field K] {x y z q : ℕ}
def System.plus (s : System K x y z) (q t : ℕ) := ord (s.v q t) (B x z s.f.ι)
def System.minus (s : System K x y z) (q t : ℕ) := ord (s.v q t) (C x z s.f.ι)
def System.save (_s : System K x y z) (q _t : ℕ) := credit q ((z^6).factorization q)

theorem weighted_const {N D : ℕ} (p : Places N D) (h : q∈p.S) (a : ℝ) :
    weighted p (fun _ _ => a) q = a := by
  unfold weighted
  rw [← Finset.sum_mul,p.unitMass q h,one_mul]

theorem weighted_le {N D : ℕ} (p : Places N D) (h : q∈p.S)
    {g h' : ℕ → ℕ → ℝ} (e : ∀ t∈p.above q, g q t ≤ h' q t) :
    weighted p g q ≤ weighted p h' q :=
  Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (e t ht) (p.nonneg q h t ht))

theorem weighted_pair {N D : ℕ} (p : Places N D) (q : ℕ)
    (a b : ℝ) (g h : ℕ → ℕ → ℝ) :
    weighted p (fun q t => a*g q t + b*h q t) q =
      a*weighted p g q+b*weighted p h q := by
  simp only [weighted,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem exchange (s : System K x y z) (h : q∈s.p.S) :
    weighted s.p s.minus q = weighted s.p s.plus q := by
  apply Finset.sum_nbij' (s.σ q) (s.σ q) (s.closed q h) (s.closed q h)
    (s.involutive q h) (s.involutive q h)
  intro t ht
  have he := s.conjugation q h t ht (z^3) x
  rw [Nat.cast_pow] at he
  rw [s.sameWeight q h t ht,System.plus,System.minus,B,C,ord,ord,he]

variable [CharZero K]
theorem half (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (s : System K x y z) (h : q∈s.p.S) :
    weighted s.p s.plus q = ((y^5).factorization q:ℝ)/2 ∧
    weighted s.p s.minus q = ((y^5).factorization q:ℝ)/2 := by
  have es : weighted s.p s.plus q + weighted s.p s.minus q =
      ((y^5).factorization q:ℝ) := by
    rw [← weighted_const s.p h ((y^5).factorization q:ℝ)]
    unfold weighted
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← mul_add]
    exact congrArg (fun a => s.p.weight q t * a)
      (sum_orders hp he s.f.hi (s.atPrime q h t ht))
  have ep := exchange s h
  constructor <;> linarith only [ep,es]

theorem weighted_slope (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (s : System K x y z) (h : q∈s.p.S) (a b : ℝ) :
    weighted s.p (fun q t => a*s.plus q t+b*s.minus q t) q =
      (a+b)/2*((y^5).factorization q:ℝ) := by
  obtain ⟨hb,hc⟩ := half hp he s h
  rw [weighted_pair s.p q a b s.plus s.minus,hb,hc]
  ring

theorem denominator (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (s : System K x y z) :
    total s.p (fun q t => s.minus q t/6) = lg (y^5)/12 := by
  rw [← log_factor_sum s.p.left,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q h
  have hm := (half hp he s h).2
  have e : weighted s.p (fun q t => s.minus q t/6) q = weighted s.p s.minus q/6 := by
    simp only [weighted,Finset.sum_div,mul_div_assoc]
  rw [e,hm]
  ring

theorem save_bound (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (s : System K x y z) {d : ℕ → ℕ → ℝ}
    (hd : ∀ q∈s.p.S, ∀ t∈s.p.above q, s.f.valrow (s.v q t) ≤ ↑(d q t)) :
    total s.p s.save ≤ total s.p d + lg (y^5)/12 := by
  rw [← denominator hp he s,← add_total]
  apply Finset.sum_le_sum
  intro q h
  apply mul_le_mul_of_nonneg_right _ (lg_ge_zero _)
  apply weighted_le s.p h
  intro t ht
  have e := WithTop.coe_le_coe.mp ((row_bound hp he s.f (s.atPrime q h t ht)).trans
    (hd q h t ht))
  exact sub_le_iff_le_add.mp e

end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.exchange
#print axioms FC.Fibre.Gauss.half
#print axioms FC.Fibre.Gauss.denominator
#print axioms FC.Fibre.Gauss.save_bound
