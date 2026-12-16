import Mathlib.RingTheory.WittVector.Complete
import Mathlib.Tactic.LinearCombination

/-! A principal kernel can be lifted from the reduction modulo q.
For each element of the kernel remove one multiple of ξ and divide
the remaining error by q, which is regular in the target ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.Local
variable {A O : Type} [CommRing A] [CommRing O] [IsDomain O]

theorem principal_of_reduction (q ξ : A) [IsAdicComplete (Ideal.span {q}) A]
    (θ : A →+* O) (hq : θ q≠0) (hξ : θ ξ=0)
    (step : ∀ x, θ x=0 → ∃ a, q ∣ x-ξ*a) (x : A) : θ x=0 ↔ ξ ∣ x := by
  constructor
  · intro hx
    let N := {z : A // θ z=0}
    have expand (z : N) : ∃ (a : A) (w : N), z.val=ξ*a+q*w.val := by
      obtain ⟨a,w,hw⟩ := step z.val z.property
      have he := congrArg θ hw
      rw [map_sub,z.property,map_mul,hξ,zero_mul,sub_zero,map_mul] at he
      exact ⟨a,⟨w,(mul_eq_zero.mp he.symm).resolve_left hq⟩,by
        change z.val=ξ*a+q*w
        linear_combination hw⟩
    choose a f hf using expand
    let z (n : ℕ) := f^[n] (⟨x,hx⟩:N)
    let s (n : ℕ) := ∑ i ∈ Finset.range n, q^i*a (z i)
    have add (n : ℕ) : s (n+1)=s n+q^n*a (z n) := Finset.sum_range_succ _ _
    have spec (n : ℕ) : x=ξ*s n+q^n*(z n).val := by
      induction n with
      | zero => simp [s,z]
      | succ n ih =>
        have he : (z n).val=ξ*a (z n)+q*(z (n+1)).val := by
          change (z n).val=ξ*a (z n)+q*(f^[n+1] (⟨x,hx⟩:N)).val
          rw [Function.iterate_succ_apply']
          exact hf (z n)
        rw [add,pow_succ]
        linear_combination ih+q^n*he
    let I := Ideal.span {q}
    let hs : AdicCompletion.AdicCauchySequence I A :=
      .mk _ _ s (by
        intro n
        simp only [I,smul_eq_mul,Ideal.mul_top,SModEq.sub_mem,Ideal.span_singleton_pow,
          Ideal.mem_span_singleton,add]
        exact ⟨-a (z n),by ring⟩)
    obtain ⟨y,hy⟩ := IsPrecomplete.prec' s hs.2
    refine ⟨y,(IsHausdorff.eq_iff_smodEq (I:=I)).mpr ?_⟩
    intro n
    have h := hy n
    simp only [I,smul_eq_mul,Ideal.mul_top,SModEq.sub_mem,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at h ⊢
    obtain ⟨b,hb⟩ := h
    exact ⟨(z n).val+ξ*b,by linear_combination spec n+ξ*hb⟩
  rintro ⟨a,rfl⟩
  rw [map_mul,hξ,zero_mul]

end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.principal_of_reduction
