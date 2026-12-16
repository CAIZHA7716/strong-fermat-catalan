import Offers
import ZeroGainGood

/-! A criterion for replacing numerical lower bounds by unaveraged
local tests. A fixed profile, one flag and a single weight are used at
a mark throughout its frequency interval. The height correction is kept
separate from the pivot sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FC.Fibre.Test
open Real Gain

abbrev Check := ℝ → ℝ → Prop

inductive Direction | short | long | axis | slope

def cost : Direction → ℝ
  | .short => log 2/2-log 3/4
  | .long => log 2/2+log 3/4
  | .axis => 0
  | .slope => log 2/2

def factor : Direction → ℚ
  | .short => 3/4
  | .long => 1/12
  | .axis => 1
  | .slope => 1/4

theorem cost_eq (d : Direction) : log (factor d : ℝ)= -4*cost d := by
  have h4 : log 4=2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  have h12 : log 12=log 3+log 4 := by
    rw [show (12:ℝ)=3*4 by norm_num,log_mul (by norm_num) (by norm_num)]
  cases d <;> norm_num only [factor,cost,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,
    log_one]
  · rw [log_div (by norm_num) (by norm_num)];linarith
  · rw [log_div (by norm_num) (by norm_num),log_one];linarith
  · rw [log_div (by norm_num) (by norm_num),log_one];linarith

def paidAt (P : Profile) (d : Direction) (c a u δ : ℝ) : Check :=
  fun g e => 0 ≤ c ∧ a ≤ c ∧ 0 ≤ u ∧ 0 < (mass P : ℝ) ∧ δ≤e ∧
    area P c a u - cost d*u ≤ (mass P : ℝ)*g

def neutral (P : Profile) (q : ℕ) (h δ : ℝ) : Check :=
  fun g e => 0≤h ∧ δ≤e ∧ Zero.Valid P q 0 (-h) g

def charged (P : Profile) (a b : Row) (d : Direction) (t δ : ℝ) :=
  paidAt P d (a.contact+t*b.contact) (a.deriv+t*b.deriv) (a.wt+t*b.wt) δ

def duo (a b : Duo) (P : Profile) (t : ℝ) (δ : ℝ := 0)
    (s : Direction := .short) (l : Direction := .long) (j : Bool) : Check :=
  if j then charged P a.l b.l l t 0 else charged P a.s b.s s t δ

theorem paid_bound {P : Profile} {d : Direction} {c a u δ g e : ℝ}
    (h : paidAt P d c a u δ g e) : δ+paid P c a u (factor d) ≤ g+e := by
  obtain ⟨_,_,_,hm,hδ,h⟩ := h
  have h1 : paid P c a u (factor d) ≤ g := by
    unfold paid
    rw [cost_eq,div_le_iff₀ hm]
    linarith only [h]
  linarith only [hδ,h1]

theorem charged_bound {P : Profile} {a b : Row} {d : Direction} {t δ g e : ℝ}
    (h : charged P a b d t δ g e) : δ+a.read b P (factor d) t ≤ g+e := paid_bound h

theorem duo_bound {a b : Duo} {P : Profile} {t δ g e : ℝ} {s l : Direction} {j : Bool}
    (h : duo a b P t δ s l j g e) : a.read b P t δ (factor s) (factor l) j ≤ g+e := by
  cases j
  · exact charged_bound (a:=a.s) (b:=b.s) (d:=s) (t:=t) h
  · have hh : charged P a.l b.l l t 0 g e := h
    simpa only [Duo.read,splitPay,ite_true,zero_add] using charged_bound hh

variable {ι : Type} [Fintype ι] {B C : ℕ} {H fee : ℝ}

/-- The same local label permutation is used on both the correction
and the pivot gain. -/
def Admits (B C : ℕ) (H fee : ℝ) (t : ℕ → ℕ → ℕ → ι → Check) :=
  ∃ s : Family B C ι H fee, ∀ q ∈ s.S, ∀ v ∈ s.above q, ∃ σ : Equiv.Perm ι,
    ∀ i, t q (B.factorization q) (C.factorization q) i (s.gain (σ i) q v) (s.adjust (σ i) q v)

theorem realize {t : ℕ → ℕ → ℕ → ι → Check} {goal : ℕ → ℕ → ℕ → ι → ℝ}
    (h : Admits B C H fee t)
    (read : ∀ q, Nat.Prime q → ∀ i g e,
      t q (B.factorization q) (C.factorization q) i g e →
      goal q (B.factorization q) (C.factorization q) i ≤ g+e) :
    Realized B C H fee goal := by
  obtain ⟨s,hs⟩ := h
  refine ⟨s,?_⟩
  intro q hq v hv
  obtain ⟨σ,h⟩ := hs q hq v hv
  exact ⟨σ,fun i => read q (s.prime q hq) i _ _ (h i)⟩

theorem large {q : ℕ} (hp : Nat.Prime q) (h2 : q≠2) (h3 : q≠3) : 5≤(q:ℝ) := by
  have h1 := hp.two_le
  have h4 : q≠4 := by intro h;rw [h] at hp;exact (by decide : ¬Nat.Prime 4) hp
  exact_mod_cast (show 5≤q by omega)

theorem f_loss2 {h g e δ : ℝ} (v : neutral f 2 h δ g e) : δ-Local24.loss2 h ≤ g+e := by
  obtain ⟨h₀,he,hv⟩ := v
  rw [Nat.cast_ofNat] at hv
  linarith only [he,Zero.f_two h₀ hv]

theorem f_loss3 {h g e δ : ℝ} (v : neutral f 3 h δ g e) : δ-Local24.loss3 h ≤ g+e := by
  obtain ⟨h₀,he,hv⟩ := v
  rw [Nat.cast_ofNat] at hv
  linarith only [he,Zero.f_three h₀ hv]

theorem f_good {q : ℕ} (hq : 5≤(q:ℝ)) {h g e δ : ℝ}
    (v : neutral f q h δ g e) : δ-h/2 ≤ g+e := by
  obtain ⟨h₀,he,hv⟩ := v
  linarith only [he,Zero.f_large hq h₀ hv]

end FC.Fibre.Test
#print axioms FC.Fibre.Test.cost_eq
#print axioms FC.Fibre.Test.duo_bound
#print axioms FC.Fibre.Test.realize
