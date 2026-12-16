import Dual24System

/-! The denominator comparison needs only the order threshold and the
square class of the full denominator. No exponent-specific input. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace FC.Thirteen.Dual.Uniform
open Real Jet Fibre Fibre.Infinity24 Refined
variable {K I : Type} [Field K] {a b N : ℕ} {t : ℤ} {z w : K} {U : I → K}

theorem magnitude {c : ℕ} {C : ℤ} (hc : C≠0) (hc' : C.natAbs=c)
    (h : ∃ r : ℚ, (C:ℚ)= -3*r^2) : C<0 ∧ Shape c := by
  obtain ⟨r,hr⟩ := h
  have hneg : C<0 := by
    have hn : (C:ℚ)≤0 := by nlinarith [sq_nonneg r]
    exact lt_of_le_of_ne (by exact_mod_cast hn) hc
  have he : (c:ℤ)= -C := by
    rw [←hc',Int.natCast_natAbs,abs_of_neg hneg]
  have hq : (c:ℚ)=3*r^2 := by
    have hq' : (c:ℚ)= -(C:ℚ) := by exact_mod_cast he
    rw [hq',hr];ring
  have cp : c≠0 := by
    intro h
    rw [h] at he
    norm_num at he
    exact hc he
  refine ⟨hneg,shape_of_square (Rat.isSquare_natCast_iff.mp ?_)⟩
  refine ⟨3*r,?_⟩
  rw [←pow_two]
  push_cast
  linear_combination 3*hq


theorem obstruction_shape {a c : ℕ} {B C : ℤ} {ζ U : ℂ} (ha : 0<a) (hb : B≠0)
    (hc : C≠0) (eq : (a:ℤ)^2+B=C) (hζ : Mark.standard ζ)
    (hf : fiber (B:ℂ) (C:ℂ) U) (hp : Mark.RationalPoint ζ U) (hc' : C.natAbs=c) :
    C<0 ∧ Shape c :=
  magnitude hc hc' (obstruction ha hb hc eq hζ hf hp)

theorem normalized_exceptional {ζ u : ℂ} (ha : 0<a) (hc : 0<N) (ht : t≠0)
    (heq : (((N:ℕ):ℤ)-t).natAbs=a^2) (hζ : Mark.standard ζ)
    (hf : fiber (t:ℂ) ((N:ℕ):ℂ) u) (hp : Mark.RationalPoint ζ u) :
    a^2+N=t.natAbs ∧ Shape N := by
  have hn : (0:ℤ)<((N:ℕ):ℤ) := by positivity
  rcases le_total t ((N:ℕ):ℤ) with h|h
  · have eq : (a:ℤ)^2+t=((N:ℕ):ℤ) := by rw [←Nat.cast_pow];omega
    have hu := obstruction_shape ha ht hn.ne' eq hζ (by simpa only [Int.cast_natCast] using hf) hp
      (show (((N:ℕ):ℤ)).natAbs=N from Int.natAbs_natCast _)
    exact (hn.not_gt hu.1).elim
  · have eq : (a:ℤ)^2+ -t= -((N:ℕ):ℤ) := by rw [←Nat.cast_pow];omega
    have hg : fiber ((-t:ℤ):ℂ) ((-((N:ℕ):ℤ):ℤ):ℂ) u := by
      unfold fiber at *
      rw [Int.cast_neg,Int.cast_neg,Int.cast_natCast,neg_mul,neg_mul,hf]
    have hu := obstruction_shape ha (neg_ne_zero.mpr ht) (neg_ne_zero.mpr hn.ne') eq hζ hg hp
      (show (-((N:ℕ):ℤ)).natAbs=N by simp)
    exact ⟨by omega,hu.2⟩

theorem exceptional_or_irrational (hp : Primitive (a^2) (b^3) (N))
    (ht : t.natAbs=b^3) (heq : (((N:ℕ):ℤ)-t).natAbs=a^2)
    (pair : Eisen z w) (hf : ∀ i,fiber (t:K) ((N:ℕ):K) (U i)) :
    (a^2+N=b^3 ∧ Shape N) ∨ ∀ i, Tail.Irrational z (U i) := by
  by_cases h : a^2+N=b^3 ∧ Shape N
  · exact Or.inl h
  right
  intro i φ hφ
  have ha : 0<a := Nat.pos_of_ne_zero (fun e => by have := hp.1; simp [e] at this)
  have hc : 0<N := Nat.pos_of_ne_zero (fun e => by have := hp.2.2.1; simp [e] at this)
  have ht' : t≠0 := by have := hp.2.1;omega
  have hf' : fiber (t:ℂ) ((N:ℕ):ℂ) (φ (U i)) := by
    simpa only [map_intCast,map_natCast] using (hf i).map φ
  have he := normalized_exceptional ha hc ht' heq (eisen_image pair φ).1 hf' hφ
  exact h ⟨he.1.trans ht,he.2⟩


def Deep (N : ℕ) := ∀ q,N.factorization q=0 ∨ 13≤N.factorization q

variable [CharZero K] {E : Type} [Field E] {v : Val K} {j : Lift v E} {q : ℕ}
theorem local_bound (high : Deep N) (s : Roots.Table K t (N)) (hv : Normal v q) (hq : q.Prime)
    (hp : Primitive (a^2) (b^3) (N)) (ht : t.natAbs=b^3)
    (he : (((N:ℕ):ℤ)-t).natAbs=a^2) {G : Quad → ℝ}
    (cols : ∀ i, Marked.Joint spectrum j q s.z (s.z^2) (s.point i)
      (choices q ((N).factorization q)) (G i)) :
    24*demand q ((N).factorization q) ≤
      ∑ i, (G i+(extra v s.z (s.z^2) (s.point i) + credit q ((b^3).factorization q))) := by
  have ha : 0<a := Nat.pos_of_ne_zero (fun e => by have := hp.1; simp [e] at this)
  have hb : 0<b := Nat.pos_of_ne_zero (fun e => by have := hp.2.1; simp [e] at this)
  have ht' : t≠0 := by have := hp.2.1;omega
  have hc := hp.2.2.1
  have pair := eisen s.hz
  let e := fun i => extra v s.z (s.z^2) (s.point i) + credit q ((b^3).factorization q)
  by_cases hn : (N).factorization q=0
  · exact Thirteen.constant (g:=G) (e:=e)
      (fun i => off_poles hv hq pair ha hb hc ht he hn (s.fiber_all ht' i.1 i.2) (cols i))
  have hm : 13≤(N).factorization q := by
    exact (high q).resolve_left hn
  have hf : Dual24Local.Quartic (((t:ℚ)/(N:ℕ):ℚ):K) s.W := s.factors
  obtain ⟨σ,hσ⟩ := Dual24Local.at_poles j hv pair hq hp.2.1 hc ht hp.2.2.2.2.2.1
    hm hf (Y:=fun i k => parameter (s.U i k)) (X:=s.U) (s.square ht' hc)
    (fun i k => (Dual24Local.from_fiber hc (s.fiber_all ht' i k)).2)
  let τ : Equiv.Perm Quad := Equiv.prodCongr σ (Equiv.refl _)
  apply Thirteen.permute (g:=G) (e:=e) τ (pay_average q hm)
  intro i
  have hh := pay_read (cols (τ i)) hq hm (hσ i.1 i.2)
  have hcredit : 0≤credit q ((b^3).factorization q) := by unfold credit;split <;> norm_num
  have hq' : quadPay (flat (polePay q ((N).factorization q) false))
      (flat (polePay q ((N).factorization q) true)) i =
      polePay q ((N).factorization q) (decide (i.1≠0)) := by
    by_cases hi : i.1=0 <;> simp [quadPay,flat,hi]
  unfold e
  rw [hq',← add_assoc]
  exact le_add_of_le_of_nonneg hh hcredit


end FC.Thirteen.Dual.Uniform
#print axioms FC.Thirteen.Dual.Uniform.exceptional_or_irrational
#print axioms FC.Thirteen.Dual.Uniform.local_bound
