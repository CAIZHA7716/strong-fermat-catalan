import ATGLocalSquareQuot
import Mathlib.RingTheory.Localization.Away.Basic

/-! Construct the actual ring H₀,₂. Surjectivity after inverting q
uses the normalization v(q)=1 and the integral bracket lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace FC.Fibre.ATG.Local.Period
open Jet
variable {A B E : Type} [CommRing A] [CommRing B] [Field E]
    {q : ℕ} {v : Val E} (p : Period A q v) (hv : Eqv v (q:E) 1)

include p hv in
theorem prime_ne : (q:A)≠0 := by
  intro h
  apply hv.ne
  rw [← map_natCast p.θ q,h,map_zero]

section
variable [Algebra A B] [IsLocalization.Away (q:A) B] (π : B →+* E)
    (hπ : ∀ z, π (algebraMap A B z)=p.θ z)

include hv hπ in
theorem away_surj : Function.Surjective π := by
  intro z
  by_cases hz : z=0
  · exact ⟨0,by rw [hz,map_zero]⟩
  obtain ⟨r,hr⟩ := Jet.finite v hz
  obtain ⟨n,hn⟩ := exists_nat_gt (-r)
  have h₀ : Ge v (z*(q:E)^n) 0 :=
    (hr.mul (hv.pow n)).ge.down (by linarith)
  obtain ⟨a,_,ha⟩ := p.lift _ h₀
  let b : B := IsLocalization.Away.invSelf (q:A)
  have h₁ : b*algebraMap A B (q:A)=1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf _
  have h₂ : π b*(q:E)=1 := by
    have h := congrArg π h₁
    rw [map_mul,hπ,map_natCast,map_one] at h
    exact h
  refine ⟨algebraMap A B a*b^n,?_⟩
  rw [map_mul,map_pow,hπ,ha,mul_assoc,← mul_pow,mul_comm (q:E),h₂,one_pow,mul_one]

include hπ in
theorem away_ker (z : B) : π z=0 ↔ algebraMap A B p.ξ ∣ z := by
  constructor
  · intro h
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (q:A) z
    have hz := congrArg π ha
    rw [map_mul,h,zero_mul,hπ] at hz
    have hd := map_dvd (algebraMap A B) ((p.ker a).mp hz.symm)
    rw [← ha] at hd
    have hi := dvd_mul_of_dvd_left hd ((IsLocalization.Away.invSelf (q:A):B)^n)
    rw [mul_assoc,← mul_pow,IsLocalization.Away.mul_invSelf,one_pow,mul_one] at hi
    exact hi
  rintro ⟨b,rfl⟩
  rw [map_mul,hπ,p.zero,zero_mul]

end

abbrev Inverted (A : Type) [CommRing A] (q : ℕ) := Localization.Away (q:A)

abbrev H₂ (p : Period A q v) :=
  Inverted A q ⧸ Ideal.span {(algebraMap A (Inverted A q) p.ξ)^2}

def thick [IsDomain A] (hq : q.Prime) (hv : Eqv v (q:E) 1) : Thick p p.H₂ := by
  have hn := p.prime_ne hv
  have : IsDomain (Inverted A q) := IsLocalization.Away.isDomain _ hn
  have he : IsUnit (p.θ (q:A)) := by rw [map_natCast]; exact hv.ne.isUnit
  let π : Inverted A q →+* E := IsLocalization.Away.lift (q:A) he
  have hπ (z : A) : π (algebraMap A (Inverted A q) z)=p.θ z :=
    IsLocalization.Away.lift_eq (q:A) he z
  have hi := IsLocalization.injective (Inverted A q)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  exact Thick.ofDomain (algebraMap A (Inverted A q)) π
    (fun h => p.xi_ne hq hv (hi (h.trans (map_zero _).symm)))
    hπ (p.away_surj hv π hπ) (p.away_ker π hπ)

end FC.Fibre.ATG.Local.Period
#print axioms FC.Fibre.ATG.Local.Period.away_surj
#print axioms FC.Fibre.ATG.Local.Period.away_ker
#print axioms FC.Fibre.ATG.Local.Period.thick
