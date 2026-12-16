import ATGLocalSigned

/-! A common denominator can be removed simultaneously at all slots.
The reparametrization is performed in A, so that the same new
numerator works at every k, preserving all earlier kernel conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet
variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {q : ℕ}
    {v : Val E} {p : Period A q v} {d u : ℚ}

theorem Period.cross (p : Period A q v) (h : d≤u) :
    (p.num d*p.den u*p.shift (u-d) ∣ p.num u*p.den d) ∧
    (p.num u*p.den d ∣ p.num d*p.den u*p.shift (u-d)) := by
  have hl := p.mul (p.brShift _ (le_max_right u 0)) (p.brShift _ (le_max_right (-d) 0))
  have hr := p.mul (p.mul (p.brShift _ (le_max_right d 0))
    (p.brShift _ (le_max_right (-u) 0))) (p.brShift _ (sub_nonneg.mpr h))
  have he : v (p.θ (p.num u*p.den d))=v (p.θ (p.num d*p.den u*p.shift (u-d))) := by
    simp only [num,den,map_mul]
    have hu := (p.order _ (le_max_right u 0)).mul (p.order _ (le_max_right (-d) 0))
    have hd := ((p.order _ (le_max_right d 0)).mul (p.order _ (le_max_right (-u) 0))).mul
      (p.order _ (sub_nonneg.mpr h))
    unfold Eqv at hu hd
    rw [hu,hd,WithTop.coe_eq_coe,← Rat.cast_add,← Rat.cast_add,← Rat.cast_add]
    congr 1
    simp only [max_def]
    split_ifs <;> linarith
  exact ⟨p.divide hr hl he.ge,p.divide hl hr he.le⟩

namespace Thick
variable (T : Thick p C)

def input (d : ℚ) (a : A) (k : ℕ) := T.signed d k*T.emb k a

theorem clear_input (d t : ℚ) (a : A) (k : ℕ) :
    T.input d a k*(T.emb k (p.den d)*T.emb k (p.den t))=
      T.emb k (p.num d*p.den t*a) := by
  rw [input,map_mul,map_mul,← T.signed_mul d k]
  ring

theorem input_eq {a b : A} (h : p.num u*p.den d*a=p.num d*p.den u*b) :
    T.input u a=T.input d b := by
  funext k
  apply ((T.den_unit u k).mul (T.den_unit d k)).mul_right_cancel
  rw [T.clear_input,h,mul_comm (T.emb k (p.den u)),T.clear_input]

theorem lower_input (h : d≤u) (a : A) :
    ∃ b, p.shift (u-d) ∣ b ∧ T.input u a=T.input d b := by
  obtain ⟨z,hz⟩ := (p.cross h).1
  exact ⟨p.shift (u-d)*(z*a),dvd_mul_right _ _,T.input_eq (by rw [hz];ring)⟩

theorem raise_input (h : d≤u) {b : A} (hb : p.shift (u-d) ∣ b) :
    ∃ a, T.input u a=T.input d b := by
  obtain ⟨z,hz⟩ := (p.cross h).2
  obtain ⟨a,rfl⟩ := hb
  refine ⟨z*a,T.input_eq ?_⟩
  rw [← mul_assoc,← hz,mul_assoc]

theorem input_range (h : d≤u) :
    Set.range (T.input u)=T.input d '' {b | p.shift (u-d) ∣ b} := by
  ext f
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb,he⟩ := T.lower_input h a
    exact ⟨b,hb,he.symm⟩
  rintro ⟨b,hb,rfl⟩
  exact T.raise_input h hb

end Thick
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Period.cross
#print axioms FC.Fibre.ATG.Local.Thick.input_range
