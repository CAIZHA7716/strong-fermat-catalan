import ATGLocalAway

/-! Every element of the first thickening is represented by an
ordinary numerator after clearing two residues. This also permits
the realization of every shifted slot in the common ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet
variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {q : ℕ}
    {v : Val E} {p : Period A q v}

theorem Period.clear (p : Period A q v) (hv : Eqv v (q:E) 1) (e : E) :
    ∃ (n : ℕ) (a : A), p.θ a=e*(q:E)^n := by
  by_cases h : e=0
  · exact ⟨0,0,by rw [map_zero,h,zero_mul]⟩
  obtain ⟨r,hr⟩ := Jet.finite v h
  obtain ⟨n,hn⟩ := exists_nat_gt (-r)
  obtain ⟨a,_,ha⟩ := p.lift _ ((hr.mul (hv.pow n)).ge.down (by linarith))
  exact ⟨n,a,ha⟩

namespace Thick
variable (T : Thick p C)

theorem unit {x : C} (hx : T.res x≠0) : IsUnit x := by
  obtain ⟨y,hy⟩ := T.surj (T.res x)⁻¹
  have h : T.res (1-x*y)=0 := by
    rw [map_sub,map_one,map_mul,hy,mul_inv_cancel₀ hx,sub_self]
  obtain ⟨z,hz⟩ := (T.exact_iff _).mp h
  have he := T.eps_mul_eps z z
  rw [hz] at he
  exact isUnit_iff_exists_inv.mpr ⟨y*(2-x*y),by linear_combination -he⟩

theorem kernel (a : A) : T.ι a=0 ↔ p.ξ^2 ∣ a := by
  constructor
  · intro ha
    obtain ⟨b,rfl⟩ := (p.ker a).mp (by rw [← T.agree,ha,map_zero])
    rw [map_mul,T.ann,T.agree,p.ker] at ha
    rw [sq]
    exact mul_dvd_mul_left _ ha
  rintro ⟨b,rfl⟩
  rw [sq,mul_assoc,map_mul,T.ann,T.agree,map_mul,p.zero,zero_mul]

theorem clear (hv : Eqv v (q:E) 1) (x : C) :
    ∃ (n : ℕ) (a : A), x*(q:C)^n=T.ι a := by
  obtain ⟨n,a,ha⟩ := p.clear hv (T.res x)
  obtain ⟨z,hz⟩ := (T.exact_iff (x*(q:C)^n-T.ι a)).mp (by
    rw [map_sub,map_mul,map_pow,map_natCast,T.agree,ha,sub_self])
  obtain ⟨m,b,hb⟩ := p.clear hv z
  have he := congrArg (fun y : C => y*(q:C)^m) hz
  change T.eps z*(q:C)^m=(x*(q:C)^n-T.ι a)*(q:C)^m at he
  rw [T.eps_mul,map_pow,map_natCast,← hb,T.eps_ξ] at he
  refine ⟨n+m,a*(q:A)^m+p.ξ*b,?_⟩
  rw [map_add,map_mul,map_pow,map_natCast,pow_add]
  linear_combination -he

end Thick
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Thick.unit
#print axioms FC.Fibre.ATG.Local.Thick.kernel
#print axioms FC.Fibre.ATG.Local.Thick.clear
