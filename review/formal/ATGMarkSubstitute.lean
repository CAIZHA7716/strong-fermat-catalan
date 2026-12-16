import ATGMarkRead

/-! Pull an ordinary symmetric-power row through the current integral column basis. Equalities use honest ring elements, and the test on the output is divisibility by a power of the slot parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Fibre.ATG.H.Power
open Jet Matrix

variable {A L E : Type} [CommRing A] [CommRing L] [Field E] {v : Val E}
variable {n : ℕ}
abbrev Vec (n : ℕ) (A : Type) := Ix n → A

def column (n : ℕ) (B : Two A) (ω : A) (u : Vec n A) := ω • (ρ n B *ᵥ u)
def output (p : Place A L v) (T : Two L) (i : Ix n) (u : Vec n A) :=
  (ρ n T *ᵥ (p.σ ∘ u)) i
def stage (p : Place A L v) (b r : ℕ) (u : Vec n A) : Vec n A :=
  fun j => p.e.ξ^(cap b r j)*u j

structure Step (p : Place A L v) (T : Two L) (j k : ℕ) (B : Two A) (ω : A) where
  D : Two L
  Z : E
  x : ℝ
  y : ℝ
  c : ℝ
  factor : T * B.map p.σ = dil (p.π^j) * D
  lead : p.Read k (p.σ ω) Z
  clear : p.θ (D 0 1)=0
  first : Eqv v (p.θ (D 0 0)) x
  last : Eqv v (p.θ (D 1 1)) y
  scalar : Eqv v Z c

variable {p : Place A L v} {T : Two L} {j k : ℕ} {B : Two A} {ω : A}
variable (s : Step p T j k B ω)

def request (p : Place A L v) (T : Two L) (j k : ℕ) (d : ℝ) (b : ℕ)
    (i : Ix n) : Request A L v (Vec n A) := ⟨p,output p T i,k+j*i.val+b,d⟩

def Step.amount (n : ℕ) (m : ℕ) :=
  s.c + (m:ℝ)*s.x + ((n:ℝ)-m)*s.y

theorem Step.pivot_val (i : Ix n) :
    Eqv v (s.Z*pivot p s.D i) (s.amount n i.val) := by
  have h := s.scalar.mul ((s.first.pow i.val).mul (s.last.pow (n-i.val)))
  rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt),←add_assoc] at h
  exact h

theorem Step.output_factor (b : ℕ) (i : Ix n) (u : Vec n A) :
    output p T i (column n B ω (stage p b (i.val+1) u)) =
      p.σ ω * (p.π^(j*i.val) * active p s.D b i u) := by
  have hc (z : Vec n A) :
      p.σ ∘ column n B ω z = p.σ ω • ((ρ n B).map p.σ *ᵥ (p.σ ∘ z)) := by
    funext l
    rw [Function.comp_apply,column,Pi.smul_apply,smul_eq_mul,map_mul,
      RingHom.map_mulVec,Pi.smul_apply,smul_eq_mul]
  rw [output,hc,mulVec_smul,mulVec_mulVec,←ρ_map,←ρ_mul,s.factor,ρ_mul,ρ_dil,
    ←mulVec_mulVec,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,←pow_mul]
  unfold active
  simp only [Matrix.mulVec,dotProduct,Function.comp_apply,stage,map_mul,map_pow,
    mul_assoc,Place.π]

theorem Step.read {i : Ix n} {b : ℕ} (hb : b < i.val ∨ b=0) (u : Vec n A) :
    p.Read (k+j*i.val+b) (output p T i (column n B ω (stage p b (i.val+1) u)))
      (s.Z*pivot p s.D i*p.e.θ (u i)) := by
  have ha := active_read hb s.clear u
  have hj : p.Read (j*i.val) (p.π^(j*i.val)) 1 :=
    ⟨1,(mul_one _).symm,map_one _⟩
  have he := s.lead.mul (hj.mul ha)
  rw [one_mul,←mul_assoc s.Z,←Nat.add_assoc] at he
  rw [s.output_factor]
  exact he

end FC.Fibre.ATG.H.Power
#print axioms FC.Fibre.ATG.H.Power.Step.output_factor
#print axioms FC.Fibre.ATG.H.Power.Step.read
