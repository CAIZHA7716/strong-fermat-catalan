import ATGLocalSlotIso
import ATGLocalConstruct

/-! Read the quotient, dividing by ξ before evaluating a first
coefficient. For an integral unscaled column this is precisely the
kernel and layer convention used by Chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.ATG.Local.Thick
open Jet
variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {q : ℕ}
    {v : Val E} {p : Period A q v} (T : Thick p C)

def read (X : C) (j : ℕ) (x : E) := ∃ y, X=(T.ι p.ξ)^j*y ∧ T.res y=x

def cut (X : C) (n : ℕ) := T.res X=0 ∧ (n=2 → X=0)

def output (s : C) (k : ℕ) (a b : A) := T.ι (p.fr k a)+s*T.ι (p.fr k b)

theorem read_zero (X : C) (x : E) : T.read X 0 x ↔ T.res X=x := by
  simp [read]

theorem read_one (X : C) (x : E) : T.read X 1 x ↔ X=T.eps x := by
  constructor
  · rintro ⟨y,rfl,rfl⟩
    rw [pow_one,T.eps_res]
  intro h
  exact ⟨T.sectionOf x,by rw [pow_one,h];rfl,T.eval _⟩

variable {T} {s : C} {r : Chart p} (he : s=T.ι r.s+T.eps r.D) {a b c : A} {k : ℕ}

include he in
theorem expand_output (k : ℕ) (a b : A) :
    T.output s k a b=T.ι (r.row k a b)+T.eps (r.D*p.θ (p.fr k b)) := by
  rw [output,he,add_mul,T.eps_mul,T.agree,Chart.row,map_add,map_mul,add_assoc]

include he in
theorem evaluate_output (k : ℕ) (a b : A) :
    T.res (T.output s k a b)=p.θ (r.row k a b) := by
  rw [expand_output he,map_add,T.agree,T.eval_eps,add_zero]

include he in
theorem first_output (hc : r.row k a b=p.ξ*c) :
    T.output s k a b=T.eps (r.linear k c b) := by
  rw [expand_output he,hc,← T.eps_ξ,Chart.linear,T.eps_add]

include he in
theorem output_read_one (k : ℕ) (a b : A) (x : E) :
    T.read (T.output s k a b) 1 x ↔
      ∃ c, r.row k a b=p.ξ*c ∧ r.linear k c b=x := by
  rw [T.read_one]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (p.ker _).mp (show p.θ (r.row k a b)=0 by
      rw [← evaluate_output he,h,T.eval_eps])
    exact ⟨c,hc,T.inj ((first_output he hc).symm.trans h)⟩
  rintro ⟨c,hc,rfl⟩
  exact first_output he hc

include he in
theorem cut_eq (k n : ℕ) (a b : A) :
    T.cut (T.output s k a b) n ↔ r.vanishes k n a b := by
  have hz := output_read_one he k a b 0
  rw [T.read_one,T.eps_zero] at hz
  rw [cut,evaluate_output he,hz]
  rfl

include he in
theorem layer_eq (k : ℕ) {j : ℕ} (hj : j<2) (a b : A) (m : ℝ) :
    (∃ x, T.read (T.output s k a b) j x ∧ Eqv v x m) ↔ r.layer k j a b m := by
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · simp [T.read_zero,evaluate_output he,Chart.layer]
  simp only [output_read_one he,Chart.layer,one_ne_zero,ite_false]
  constructor
  · rintro ⟨x,⟨c,hc,rfl⟩,hx⟩
    exact ⟨c,hc,hx⟩
  rintro ⟨c,hc,hx⟩
  exact ⟨_,⟨c,hc,rfl⟩,hx⟩

end FC.Fibre.ATG.Local.Thick
#print axioms FC.Fibre.ATG.Local.Thick.cut_eq
#print axioms FC.Fibre.ATG.Local.Thick.layer_eq
