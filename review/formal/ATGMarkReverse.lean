import ATGMarkOrbit
import ATGLocalWittPeriod
import ATGLocalEvaluation

/-! For a later parameter at an earlier slot, the valuation is the reciprocal Frobenius power. A preimage of the distinguished Teichmüller bracket gives the exact value, including at the dyadic prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet
open scoped Local.Cp

variable {A E : Type} [CommRing A] [Field E] {v : Val E} {q : ℕ}
variable (p : Local.Period A q v)

def Rooted := ∀ k : ℕ, ∃ b : A,p.br b ∧ p.fr k b=p.π

theorem cp_rooted (q : ℕ) [Fact q.Prime] : Rooted (Local.Cp.period q) := by
  intro k
  induction k with
  | zero => exact ⟨_,(Local.Cp.period q).brπ,rfl⟩
  | succ k ih =>
    obtain ⟨b,⟨x,rfl⟩,hx⟩ := ih
    obtain ⟨y,hy⟩ := surjective_frobenius (Local.Cp.Flat q) q x
    refine ⟨Local.Cp.teich q y,⟨_,rfl⟩,?_⟩
    have he : (Local.Cp.period q).fr 1 (Local.Cp.teich q y)=Local.Cp.teich q x := by
      rw [Local.Period.fr_one,(Local.Cp.period q).frob (show
        (Local.Cp.period q).br (Local.Cp.teich q y) from ⟨_,rfl⟩),←map_pow]
      exact congrArg (Local.Cp.teich q) hy
    rw [Nat.add_comm k 1,Local.Period.fr_add,he,hx]

variable {p} (hq : q.Prime) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F)

include hq hv hf in
theorem reverse_contact (hr : Rooted p) {k : ℕ} (hk : 0<k) :
    Eqv v (p.θ (p.divisor hf k)) (1/(q:ℝ)^k) := by
  obtain ⟨b,hb,he⟩ := hr k
  have hh : p.divisor hf k=(q:A)-b := by
    apply (p.fr_bijective hf k).injective
    rw [p.image_divisor,map_sub,map_natCast,he,p.gen]
  have hp : p.θ b^(q^k)=(q:E) := by rw [←p.mapped hb,he,p.eval_pi]
  have hn : p.θ b≠0 := by
    intro h
    apply hv.ne
    rw [←hp,h,zero_pow (pow_pos hq.pos k).ne']
  obtain ⟨x,hx⟩ := Jet.finite v hn
  have ht := hx.pow (q^k)
  rw [hp,Nat.cast_pow] at ht
  have hq' : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  have hp' : 1<(q:ℝ)^k := one_lt_pow₀ hq' hk.ne'
  have hx' : x=1/(q:ℝ)^k := (eq_div_iff (by linarith : (q:ℝ)^k≠0)).mpr
    ((mul_comm _ _).trans (ht.unique hv))
  rw [hx'] at hx
  have hs := hx.sub hv ((div_lt_one (by linarith)).mpr hp')
  rw [hh,map_sub,map_natCast]
  rw [Eqv,←v.map_neg,neg_sub]
  exact hs

include hq hv hf in
theorem slot_contact (hr : Rooted p) {i j : ℕ} (h : i≠j) :
    Eqv v ((p.eval hf i).θ (p.eval hf j).ξ) (contact q i j) := by
  change Eqv v (p.θ (p.fr i (p.divisor hf j))) _
  rcases lt_or_gt_of_ne h with hi|hi
  · have hh : p.fr i (p.divisor hf j)=p.divisor hf (j-i) := by
      apply (p.fr_bijective hf (j-i)).injective
      rw [←p.fr_add,Nat.add_sub_of_le hi.le,p.image_divisor,p.image_divisor]
    rw [hh,contact,ite_eq_right h,max_eq_right hi.le]
    have he := reverse_contact hq hv hf hr (show 0<j-i by omega)
    have hp := zero_lt_one.trans (show (1:ℝ)<q by exact_mod_cast hq.one_lt)
    rwa [pow_sub₀ _ hp.ne' hi.le,one_div,mul_inv,inv_inv,mul_comm,←div_eq_mul_inv] at he
  have hh : p.fr i (p.divisor hf j)=p.fr (i-j) p.ξ := by
    rw [←p.image_divisor hf j,←p.fr_add,Nat.add_sub_of_le hi.le]
  rw [hh,contact_left (show (1:ℝ)<q by exact_mod_cast hq.one_lt) hi]
  exact p.contact hq hv (by omega)

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.cp_rooted
#print axioms FC.Fibre.ATG.H.Power.slot_contact
