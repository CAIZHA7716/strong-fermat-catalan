import HeightSum12
import HeightSum24Marks
import EtaUnit

/-! At an odd prime where j is a unit, the second square in the
twelve-point model removes the apparent singularity over j = -1.
This includes residue characteristic three. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Infinity12
open Jet
variable {K E : Type} [Field K] [Field E] {ν : Val K} {J : Lift ν E}
    {x z w r : K} {a b d : ℝ} {n A B C q : ℕ} {j : ℚ}

theorem diff_power (hx : Ge ν x 0) (h : Ge ν (1-x) d) (n : ℕ) : Ge ν (1-x^n) d := by
  induction n with
  | zero => rw [pow_zero,sub_self];exact Ge.zero _ _
  | succ n ih =>
    have hu := h.add ((hx.mul ih).down (by simp))
    rw [show 1-x+x*(1-x^n)=1-x^(n+1) by ring] at hu
    exact hu

theorem unit_data (s : Scale ν 0 b) (hf : root r x) (hj : Eqv ν r 0) :
    Eqv ν x 0 ∧ Eqv ν (x^6-1) 0 ∧ Eqv ν (1-x) 0 := by
  have hr := root_order (b:=0) (c:=0) s hf (hj.shift (by norm_num))
  norm_num at hr
  have hx : Eqv ν x 0 :=
    Eqv.shift (show Eqv ν x (Gauss.ord ν x) from Gauss.finite ν (root_ne hf)) hr
  have h₆ := (s.four.mul hj).mul (hx.pow 6)
  unfold root at hf
  rw [← hf,mul_zero,zero_add,mul_zero,zero_add] at h₆
  have he := h₆.unit_root (by decide)
  refine ⟨hx,he,?_⟩
  by_contra hne
  obtain ⟨d,hpos,hd⟩ := Eqv.of_ge ((val_one ν).ge.sub hx.ge) hne
  exact hpos.not_ge ((diff_power hx.ge hd 6).swap.bound he)

theorem square_regular (s : Scale ν 0 b) (h : Reg J (x^2) 0)
    (he : Eqv ν (x^2) d) (hd : d=0 ∨ 2≤d) (hl : Log J (x^2) (-1)) :
    Reg J x 0 := by
  have hn : Eqv ν ((2:ℕ):K) 0 := by simpa using s.two
  rcases hd with hd|hd
  · subst d
    exact ⟨(he.unit_root (by decide)).ge,h.2.pull_unit he hn (by decide) le_rfl⟩
  have hv := he.root (by decide)
  rw [Nat.cast_ofNat] at hv
  exact (hl.root hv.ne hn (by norm_num)).reg hv (by linarith) (by linarith)

variable [CharZero K]

theorem abs_regular (J : Lift ν E) (hv : Normal ν q) (hc : 0<C)
    (hC : C.factorization q=0) (hj : |j|=(A:ℚ)/C) : Reg J (j:K) 0 := by
  have h : Reg J ((|j|:ℚ):K) 0 := by
    rw [hj]
    simpa using reg_ratio J hv hc hC (A:ℤ)
  rcases le_total 0 j with hj|hj
  · rwa [abs_of_nonneg hj] at h
  · rw [abs_of_nonpos hj,Rat.cast_neg] at h
    simpa only [neg_neg] using h.neg le_rfl

def half (x : K) := (x^6+1)/(2*x^3)

theorem half_eq (hx : x≠0) : x^6+1=(2*half x)*x^3 := by
  unfold half;field_simp

theorem half_sq (hf : root r x) : half x ^ 2=r+1 := by
  have hx := root_ne hf
  unfold half
  field_simp
  unfold root at hf
  linear_combination hf

theorem half_regular (J : Lift ν E) (hv : Normal ν q) (hq : q.Prime) (h₂ : q≠2)
    (ha : 0<A) (hc : 0<C) (hA : A.factorization q≠1) (hC : C.factorization q=0)
    (hr : |j+1|=(A:ℚ)/C) (hf : root (j:K) x) : Reg J (half x) 0 := by
  have s := normal_at hv
  unfold At at s
  rw [ite_eq_right h₂] at s
  have he := j_order hv ha hc hr
  rw [hC,Nat.cast_zero,sub_zero] at he
  have hl := ratio_log (rational_law J hv hq) he
  have hu := abs_regular J hv hc hC hr
  rw [Rat.cast_add,Rat.cast_one,← half_sq hf] at he hl hu
  apply square_regular s hu he _ hl
  exact_mod_cast (show A.factorization q=0 ∨ 2≤A.factorization q by omega)

theorem half_implicit (s : Scale ν 0 b) (hx : Eqv ν x 0) (hy : Eqv ν (x^6-1) 0)
    (hh : Reg J (half x) 0) : Log J x (-b) := by
  have h₂ : Reg J 2 0 := by simpa using reg_nat J 2 le_rfl
  have h := Lin.mono J hx.ge hx.ne
  have hl := (h 6).add (reg_one J le_rfl).lin
  have hr := Lin.scale (h₂.mul hh le_rfl) (h 3)
  have hd := hl.same hr (half_eq hx.ne)
  have he := congrArg J.φ (half_eq hx.ne)
  simp only [map_mul,map_pow,map_add,map_one,map_ofNat,Nat.cast_ofNat] at he hd
  have h₁ : Ge J.w (J.φ (3*(x^6-1))*J.L x) 0 := by
    convert hd using 1
    rw [map_mul,map_ofNat,map_sub,map_pow,map_one]
    linear_combination -3*J.L x*he
  exact (h₁.cancel ((s.three.mul hy).map J)).down (by linarith)

theorem odd_data (J : Lift ν E) (hv : Normal ν q) (hq : q.Prime) (h₂ : q≠2)
    (hp : Primitive A B C) (hA : A.factorization q≠1)
    (hB : B.factorization q=0) (hC : C.factorization q=0)
    (hr : Ratio12 A B C j) (hf : root (j:K) x) :
    Eqv ν (1-x) 0 ∧ Reg J x (-(if q=3 then 1 else 0)) := by
  have hs := normal_at hv
  unfold At at hs
  rw [ite_eq_right h₂] at hs
  have hj := j_order hv hp.2.1 hp.2.2.1 hr.1
  rw [hB,hC,Nat.cast_zero,sub_zero] at hj
  obtain ⟨hx,hy,he⟩ := unit_data hs hf hj
  have hh := half_regular J hv hq h₂ hp.1 hp.2.2.1 hA hC hr.2 hf
  exact ⟨he,(half_implicit hs hx hy hh).reg hx le_rfl (by linarith)⟩

theorem odd_chart (J : Lift ν E) (hv : Normal ν q) (hq : q.Prime) (h₂ : q≠2)
    (hp : Primitive A B C) (hA : A.factorization q≠1)
    (hB : B.factorization q=0) (hC : C.factorization q=0)
    (hr : Ratio12 A B C j) (hf : root (j:K) x) (pair : Eisen z w) :
    InChart J z w x (if q=3 then 1/2 else 0) := by
  obtain ⟨he,hreg⟩ := odd_data J hv hq h₂ hp hA hB hC hr hf
  apply chart_of_diff (normal_at hv) (rational_law J hv hq) pair hreg.1 (fun _ => he) hreg.2
  all_goals split_ifs <;> norm_num

end FC.Fibre.Infinity12
#print axioms FC.Fibre.Infinity12.unit_data
#print axioms FC.Fibre.Infinity12.half_regular
#print axioms FC.Fibre.Infinity12.half_implicit
#print axioms FC.Fibre.Infinity12.odd_chart
