import ATGMarkPivots

/-! A single map of coefficient copies and divisors for each evaluation. Only the product valuation of the parameters is used, not equality separately across the embeddings. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix Finset

namespace Joint
variable {E : Type} [Field E] {e : ℕ} {v : Val E}
variable {A L : Type} [CommRing A] [CommRing L] {x a : ℝ}

structure Change (A L : Type) [CommRing A] [CommRing L] (v : Val E) (e : ℕ) (x : ℝ) where
  U : Sq e E
  w : Place A L v → V e E
  basis : Eqv v U.det x
  parameters : ∀ p,Eqv v (∏ i,w p i) (2*x)

namespace Change
variable (b : Change A L v e x)

def mapAt (p : Place A L v) (j : ℕ) : Sq e E :=
  diagonal (fun i => (b.w p i)^j)*b.U

def different (j : ℕ) (x : ℝ) := (2*j+1)*x

theorem det (p : Place A L v) (j : ℕ) :
    Eqv v (b.mapAt p j).det (different j x) := by
  rw [mapAt,det_mul,det_diagonal,prod_pow,different,show (2*(j:ℝ)+1)*x=j*(2*x)+x by ring]
  exact ((b.parameters p).pow j).mul b.basis

theorem scaled (p : Place A L v) (j : ℕ) {r : E} (ha : Eqv v r a) :
    Eqv v (b.mapAt p j*diagonal (fun _ => r)).det (e*a+different j x) := by
  rw [det_mul,det_diagonal,prod_const,card_univ,Fintype.card_fin,add_comm]
  exact (b.det p j).mul (ha.pow e)

theorem inj (p : Place A L v) (j : ℕ) : Function.Injective (b.mapAt p j).mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero (b.det p j).ne

end Change

end Joint

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Joint.Change.det
#print axioms FC.Fibre.ATG.H.Power.Joint.Change.scaled
