import ATGLocalTwo

/-! Transport the evaluation to each slot. Products of squared
generators of earlier evaluation kernels separate all slots needed
for the two-layer application. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.Local.Period
open Jet
variable {A E : Type} [CommRing A] [Field E] {q : ℕ} {v : Val E}
    (p : Period A q v) (hf : Function.Bijective p.F)

theorem fr_add (m n : ℕ) (x : A) : p.fr (m+n) x = p.fr n (p.fr m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,fr,RingHom.comp_apply,ih];rfl

include hf in
theorem fr_bijective (k : ℕ) : Function.Bijective (p.fr k) := by
  induction k with
  | zero => exact Function.bijective_id
  | succ k ih => exact hf.comp ih

def divisor (k : ℕ) := (p.fr_bijective hf k).surjective p.ξ |>.choose

theorem image_divisor (k : ℕ) : p.fr k (p.divisor hf k)=p.ξ :=
  ((p.fr_bijective hf k).surjective p.ξ).choose_spec

def eval (k : ℕ) : Evaluation A v where
  θ := p.θ.comp (p.fr k)
  ξ := p.divisor hf k
  integral a := p.integral _
  lift z hz := by
    obtain ⟨b,_,he⟩ := p.lift z hz
    obtain ⟨a,ha⟩ := (p.fr_bijective hf k).surjective b
    exact ⟨a,by rw [RingHom.comp_apply,ha,he]⟩
  ker a := by
    rw [RingHom.comp_apply,p.ker]
    constructor
    · rintro ⟨c,hc⟩
      obtain ⟨b,hb⟩ := (p.fr_bijective hf k).surjective c
      exact ⟨b,(p.fr_bijective hf k).injective (by rw [map_mul,p.image_divisor,hb,hc])⟩
    rintro ⟨c,rfl⟩
    rw [map_mul,p.image_divisor]
    exact dvd_mul_right _ _

def guard (k : ℕ) := ∏ i∈Finset.range k, (p.divisor hf i)^2

theorem guard_dvd {i k : ℕ} (hi : i<k) : p.ξ^2 ∣ p.fr i (p.guard hf k) := by
  rw [guard,map_prod]
  have h := Finset.dvd_prod_of_mem (fun a => p.fr i (p.divisor hf a ^2)) (Finset.mem_range.mpr hi)
  rwa [map_pow,p.image_divisor] at h

theorem guard_ne (hq : Nat.Prime q) (hv : Eqv v (q:E) 1) (k : ℕ) :
    p.θ (p.fr k (p.guard hf k))≠0 := by
  rw [guard,map_prod,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hik := Finset.mem_range.mp hi
  have he : p.fr k (p.divisor hf i)=p.fr (k-i) p.ξ := by
    conv_lhs => arg 1; arg 2; rw [← Nat.add_sub_of_le hik.le]
    rw [p.fr_add,p.image_divisor]
  rw [map_pow,map_pow,he]
  exact pow_ne_zero 2 (p.contact hq hv (k:=k-i) (by omega)).ne

def coeff (a : A) : A := Function.invFun (fun c => p.ξ*c) a

theorem coeff_mul [IsDomain A] (hξ : p.ξ≠0) (c : A) : p.coeff (p.ξ*c)=c :=
  Function.leftInverse_invFun (f:=fun t : A => p.ξ*t)
    (fun _ _ h => mul_left_cancel₀ hξ h) c

theorem coeff_eq [IsDomain A] (hξ : p.ξ≠0) {a : A} (ha : p.θ a=0) :
    a=p.ξ*p.coeff a := by
  obtain ⟨c,rfl⟩ := (p.ker _).mp ha
  rw [p.coeff_mul hξ]

end FC.Fibre.ATG.Local.Period
#print axioms FC.Fibre.ATG.Local.Period.eval
#print axioms FC.Fibre.ATG.Local.Period.guard_dvd
#print axioms FC.Fibre.ATG.Local.Period.guard_ne
