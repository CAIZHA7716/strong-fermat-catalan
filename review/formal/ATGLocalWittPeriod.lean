import ATGLocalCpVal
import ATGLocalTheta

/-! The concrete period data. Each nonnegative rational is realized
by a root of an integral power of q and then by a compatible lift. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.Local.Cp
open Jet
variable {q : ℕ} [hq : Fact q.Prime]

def evaluation (q : ℕ) [Fact q.Prime] : Inf q →+* ℂ_[q] := (incl q).comp (theta q)
def pure (x : Inf q) := ∃ a, teich q a=x

theorem eval_teich (x : Flat q) : evaluation q (teich q x)=incl q (PreTilt.untilt x) := by
  rw [evaluation,RingHom.comp_apply,teich_image]

theorem ker (x : Inf q) : evaluation q x=0 ↔ gen q ∣ x := by
  rw [← theta_kernel,evaluation,RingHom.comp_apply,← map_zero (incl q),inj.eq_iff]

theorem pure_one : pure (1:Inf q) := ⟨1,map_one _⟩

theorem pure_mul {x y : Inf q} (hx : pure x) (hy : pure y) : pure (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,map_mul _ _ _⟩

theorem pure_dvd {x y : Inf q} (hx : pure x) (hy : pure y)
    (hv : val q (evaluation q x)≤val q (evaluation q y)) : x ∣ y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [val_le,eval_teich,eval_teich,← dvd_iff] at hv
  exact map_dvd (teich q) (flat_division hv)

theorem lift_of_ge {x : ℂ_[q]} (h : Ge (val q) x 0) : ∃ b, pure b ∧ evaluation q b=x := by
  obtain ⟨a,rfl⟩ := int_of_le (ge_zero.mp h)
  exact ⟨teich q (chooseTilt a),⟨_,rfl⟩,by rw [eval_teich,tilt_spec]⟩

theorem exists_order (q : ℕ) [Fact q.Prime] {d : ℚ} (hd : 0≤d) :
    ∃ b, pure b ∧ Eqv (val q) (evaluation q b) d := by
  obtain ⟨z,hz⟩ := root ((q:O q)^d.num.toNat) d.den_pos
  have hp : incl q z ^ d.den=(q:ℂ_[q])^d.num.toNat := by
    rw [← map_pow,hz,map_pow,map_natCast]
  have hn : incl q z≠0 := by
    intro h
    rw [h,zero_pow d.den_pos.ne'] at hp
    exact pow_ne_zero _ (val_q (q:=q)).ne hp.symm
  obtain ⟨r,hr⟩ := Jet.finite (val q) hn
  have he := hr.pow d.den
  rw [hp] at he
  have h := he.unique (val_q.pow _)
  have hd' : 0<(d.den:ℝ) := by exact_mod_cast d.den_pos
  have heq : (d:ℝ)=r := by
    rw [Rat.cast_def,div_eq_iff hd'.ne',← Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd),
      Int.cast_natCast]
    linarith only [h]
  exact ⟨teich q (chooseTilt z),⟨_,rfl⟩,by rw [eval_teich,tilt_spec,heq];exact hr⟩

def shift (q : ℕ) [Fact q.Prime] (d : ℚ) : Inf q :=
  if h : 0<d then Classical.choose (exists_order q h.le) else 1

theorem shift_spec (q : ℕ) [Fact q.Prime] (d : ℚ) (hd : 0≤d) :
    pure (shift q d) ∧ Eqv (val q) (evaluation q (shift q d)) d := by
  rcases hd.eq_or_lt with rfl|h
  · have he : shift q 0=1 := by simp [shift]
    rw [he,map_one,Rat.cast_zero]
    exact ⟨pure_one,(val q).map_one⟩
  rw [shift,dite_eq_left h]
  exact Classical.choose_spec (exists_order q h.le)

def period (q : ℕ) [Fact q.Prime] : Period (Inf q) q (val q) where
  θ := evaluation q
  F := WittVector.frobenius
  ξ := gen q
  π := teich q (principalTilt q)
  br := pure
  integral x := ge_zero.mpr (le_one (theta q x))
  ker := ker
  gen := rfl
  brπ := ⟨_,rfl⟩
  br1 := pure_one
  mul := pure_mul
  frob := by rintro _ ⟨a,rfl⟩; exact teich_frob a
  divide := pure_dvd
  lift _ hx := lift_of_ge hx
  shift := shift q
  shift0 := by simp [shift]
  brShift d hd := (shift_spec q d hd).1
  order d hd := (shift_spec q d hd).2

theorem period_bij : Function.Bijective (period q).F := frob_bij

end FC.Fibre.ATG.Local.Cp
#print axioms FC.Fibre.ATG.Local.Cp.exists_order
#print axioms FC.Fibre.ATG.Local.Cp.period
#print axioms FC.Fibre.ATG.Local.Cp.period_bij
