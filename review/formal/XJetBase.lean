import XBridge
import OcticJetOrder
import RationalPlace
import ZeroChart

/-! Local input for X. The signs of the two unmeasured terms are
allowed to differ. The conditions are obtained from the actual
quartic or quintic factorization. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace FC.Fibre.X
open Jet Factors Cubic

abbrev ν := Octic.m
abbrev e₂ := Octic.e
def e₃ (q : ℕ) : ℝ := if q=3 then 1 else 0

def Large (n q b : ℕ) :=
  b=0 ∨ 4≤b ∨ (q=2 ∧ ((n=4 ∧ b=2) ∨ (n=5 ∧ b=3)))

structure Input (n A B C : ℕ) : Prop where
  hp : Primitive A B C
  hn : n=4 ∨ n=5
  aa : ∀ q, A.factorization q=0 ∨ (q=2 ∧ A.factorization q=1) ∨
    (3≤A.factorization q ∧ (q=2 → 4≤A.factorization q))
  bb : ∀ q, Large n q (B.factorization q)
  cc : ∀ q, Large n q (C.factorization q)

variable {K E : Type} [Field K] [Field E] {v : Val K}
  {n A B C q z g u w : ℕ} {a b : K} {d : ℝ}

theorem split_input (hn : n=4 ∨ n=5) (p : Pair n (z^3) g B C u w)
    (h : Hyp n g ((3-g)*z^3) B C) : Input n ((3-g)*z^3) B C := by
  refine ⟨p.prim,hn,?_,?_,?_⟩
  · intro q
    obtain ⟨k,hk⟩ := (h.1 q).1
    have he : g=2 → q=2 → ((3-g)*z^3).factorization q=0 := by
      intro hg hq
      subst q
      have hp := h.2 hg
      have hd : 2≤B.factorization 2 := by
        rcases hn with rfl|rfl
        · exact (hp.1 rfl).2.2
        · have := hp.2 rfl;omega
      by_contra h0
      have ha : ν 2 ((3-g)*z^3)≠0 := by unfold ν Octic.m;exact_mod_cast h0
      have hb : ν 2 B≠0 := by unfold ν Octic.m;exact_mod_cast (show B.factorization 2≠0 by omega)
      have he := Nat.dvd_gcd (Octic.m_ne ha) (Octic.m_ne hb)
      rw [p.prim.2.2.2.1] at he
      exact Nat.prime_two.not_dvd_one he
    have := p.gcdCase
    split at hk <;> omega
  · intro q
    have hp := (h.1 q).2.1
    unfold Quartic.WideOrder at hp
    unfold Large
    have even : n=4 → q=2 → 2∣B.factorization q := by
      intro hn' hq
      subst q
      rcases p.gcdCase with hg|hg
      · have he := p.dpow
        rw [hg,one_pow,one_mul] at he
        rw [he,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hn']
        omega
      · exact ((h.2 hg).1 hn').1
    omega
  · intro q
    unfold Large
    rw [p.epow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    rcases hn with rfl|rfl <;> omega

theorem Input.swap (h : Input n A B C) : Input n A C B :=
  ⟨prim23 h.hp,h.hn,h.aa,h.cc,h.bb⟩

theorem Input.positive (h : Input n A B C) : 0<A ∧ 0<B ∧ 0<C :=
  ⟨h.hp.1,h.hp.2.1,h.hp.2.2.1⟩

theorem split_orders (hq : q.Prime) (h : B.gcd C=1) :
    ν q B=0 ∨ ν q C=0 := by
  by_cases hb : ν q B=0
  · exact Or.inl hb
  right
  by_contra hc
  have hh := Nat.dvd_gcd (Octic.m_ne hb) (Octic.m_ne hc)
  rw [h] at hh
  exact hq.not_dvd_one hh

theorem Input.units (h : Input n A B C) (hq : q.Prime) (ha : ν q A≠0) :
    ν q B=0 ∧ ν q C=0 :=
  ⟨(split_orders hq h.hp.2.2.2.1).resolve_left ha,
    (split_orders hq h.hp.2.2.2.2.1).resolve_left ha⟩

def Signed (a b : K) := a=b ∨ a= -b

theorem Signed.val (h : Signed a b) (hb : Eqv v b d) : Eqv v a d := by
  rcases h with rfl|rfl
  · exact hb
  · exact hb.neg

theorem Signed.log (h : Signed a b) {j : Lift v E} (hb : Log j b d)
    (hn : b≠0) (hd : d≤0) : Log j a d := by
  rcases h with rfl|rfl
  · exact hb
  · rw [←neg_one_mul]
    exact ((Gauss.Jets.log_neg1 j).down hd).mul hb (neg_ne_zero.mpr one_ne_zero) hn hd

structure Param (K : Type) [Field K] (A B C : ℕ) where
  i : K
  t : K
  hi : i^2= -1
  ht : Signed ((C:K)*t^4) (B:K)
  ha : Signed ((C:K)*(1-t^4)) (A:K)

namespace Param
variable (p : Param K A B C)

def R := p.i*(1+p.t)/(1-p.t)

def neg : Param K A B C where
  i := p.i
  t := -p.t
  hi := p.hi
  ht := by rw [show (-p.t)^4=p.t^4 by ring];exact p.ht
  ha := by rw [show (-p.t)^4=p.t^4 by ring];exact p.ha

theorem i4 : p.i^4=1 := by rw [show 4=2*2 by decide,pow_mul,p.hi];norm_num

def rot : Param K A B C where
  i := p.i
  t := p.i*p.t
  hi := p.hi
  ht := by rw [mul_pow,p.i4,one_mul];exact p.ht
  ha := by rw [mul_pow,p.i4,one_mul];exact p.ha

theorem t4 (h : Input n A B C) (hv : Normal v q) :
    Eqv v (p.t^4) (ν q B-ν q C) := by
  have hB : Eqv v (B:K) (ν q B) := hv _ h.hp.2.1
  have hC : Eqv v (C:K) (ν q C) := hv _ h.hp.2.2.1
  have hh := (p.ht.val hB).div hC
  rwa [mul_div_cancel_left₀ _ hC.ne] at hh

theorem tVal (h : Input n A B C) (hv : Normal v q) :
    Eqv v p.t ((ν q B-ν q C)/4) := by simpa using (p.t4 h hv).root (by decide)

theorem a4 (h : Input n A B C) (hv : Normal v q) :
    Eqv v (1-p.t^4) (ν q A-ν q C) := by
  have hA : Eqv v (A:K) (ν q A) := hv _ h.hp.1
  have hC : Eqv v (C:K) (ν q C) := hv _ h.hp.2.2.1
  have hh := (p.ha.val hA).div hC
  rwa [mul_div_cancel_left₀ _ hC.ne] at hh

variable [CharZero K]

theorem nz (h : Input n A B C) : p.t≠0 := by
  have hb : (B:K)≠0 := by exact_mod_cast h.hp.2.1.ne'
  intro e
  have hh := p.ht
  simp [Signed,e,hb] at hh
  exact hb hh.symm

theorem sides (h : Input n A B C) : 1-p.t≠0 ∧ 1+p.t≠0 := by
  have ha : (A:K)≠0 := by exact_mod_cast h.hp.1.ne'
  have hn : 1-p.t^4≠0 := by
    intro e
    have hh := p.ha
    simp [Signed,e,ha] at hh
    exact ha hh.symm
  constructor
  · intro e;apply hn;rw [←sub_eq_zero.mp e];norm_num
  · intro e;apply hn;rw [show p.t= -1 by linear_combination e];norm_num

def swap (h : Input n A B C) : Param K A C B where
  i := -p.i
  t := p.t⁻¹
  hi := by rw [neg_sq];exact p.hi
  ht := by
    have he := p.nz h
    rcases p.ht with ht|ht
    · left;field_simp;linear_combination -ht
    · right;field_simp;linear_combination ht
  ha := by
    have he := p.nz h
    rcases p.ht with ht|ht <;> rcases p.ha with ha|ha
    · right;rw [mul_sub,mul_one,←ht,mul_assoc,←mul_pow,mul_inv_cancel₀ he,one_pow,mul_one]
      linear_combination -ha
    · left;rw [mul_sub,mul_one,←ht,mul_assoc,←mul_pow,mul_inv_cancel₀ he,one_pow,mul_one]
      linear_combination -ha
    · left;rw [mul_sub,mul_one,show (B:K)= -(C*p.t^4) by linear_combination ht,
        neg_mul,mul_assoc,←mul_pow,mul_inv_cancel₀ he,one_pow,mul_one]
      linear_combination ha
    · right;rw [mul_sub,mul_one,show (B:K)= -(C*p.t^4) by linear_combination ht,
        neg_mul,mul_assoc,←mul_pow,mul_inv_cancel₀ he,one_pow,mul_one]
      linear_combination ha

theorem swap_R (h : Input n A B C) : (p.swap h).R=p.R := by
  have ht := p.nz h
  have h1 := (p.sides h).1
  have h2 := ((p.swap h).sides h.swap).1
  dsimp only [swap] at h2
  dsimp only [R,swap]
  rw [div_eq_div_iff h2 h1]
  field_simp
  ring

end Param
end FC.Fibre.X
#print axioms FC.Fibre.X.split_input
#print axioms FC.Fibre.X.Param.swap_R
