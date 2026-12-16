import FeeBridgeChange

/-! The interval terms of the constant-mark comparison, with the
always admissible upper sign in the reflected term. Intervals are
stored in increasing reciprocal frequency, as in FC.Fees. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.FeeBridge
open Real MeasureTheory Set intervalIntegral Fees

def Proper (I : Interval) :=
  (1:ℝ)/5≤I.1 ∧ I.1<I.2.1 ∧ I.2.1≤1 ∧ 0≤I.2.2

def T (I : Interval) := (I.1)⁻¹/(I.2.1)⁻¹
def width (I : Interval) := ∫ u in (I.2.1)⁻¹..(I.1)⁻¹, (1:ℝ)/u^2
def weight (I : Interval) := I.2.2 * width I
def H (x : ℝ) := (x*log x-(x-1)*log (x-1))/(x-1)
def diag (I : Interval) := (I.2.2)^2 * width I * (H (T I)-G)/2
def near (I J : Interval) :=
  -(I.2.2*J.2.2)/2 * Hrect true I.1 I.2.1 J.1 J.2.1
def far (I J : Interval) :=
  I.2.2*J.2.2/4 * Hrect false I.1 I.2.1 J.1 J.2.1

variable {I J : Interval}

theorem Proper.left (h : Proper I) : 0<I.1 := by linarith only [h.1]
theorem Proper.right (h : Proper I) : 0<I.2.1 := h.left.trans h.2.1

theorem width_eq (h : Proper I) : width I = I.2.1-I.1 := by
  simpa only [width,intervalIntegral.integral_const,smul_eq_mul,mul_one]
    using reciprocal h.left h.right (fun _ => 1)

theorem weight_eq (h : Proper I) : weight I = mass I := by rw [weight,width_eq h];rfl

theorem shape {a b : ℝ} (ha : 0<a) (hab : a<b) :
    (b-a)*H (b/a) = ff b-ff a-ff (b-a) := by
  have hb := ha.trans hab
  have hba := sub_pos.mpr hab
  unfold H ff
  rw [show b/a-1 = (b-a)/a by field_simp,log_div hb.ne' ha.ne',
    log_div hba.ne' ha.ne']
  field_simp
  ring

theorem diag_eq (h : Proper I) : diag I = diagonal I := by
  obtain ⟨a,b,k⟩ := I
  have ht : T (a,b,k) = b/a := by simp only [T,div_eq_mul_inv,inv_inv];ring
  have h' := width_eq h
  change width (a,b,k) = b-a at h'
  have hs : (b-a)*H (b/a) = ff b-ff a-ff (b-a) := shape h.left h.2.1
  simp only [diag,h',ht,Fees.diagonal]
  linear_combination k^2/2*hs

theorem near_eq (h : Proper I) (h' : Proper J) (he : I.2.1≤J.1) :
    near I J = common I J := by
  obtain ⟨a,b,k⟩ := I
  obtain ⟨c,d,r⟩ := J
  change b≤c at he
  have hint : Hrect true a b c d = ff (d-a)-ff (c-a)-ff (d-b)+ff (c-b) :=
    Hcommon h.left h.2.1.le he h'.2.1.le
  simp only [near,common,he,ite_true,hint]
  ring

theorem far_eq (h : Proper I) (h' : Proper J) : far I J = reflected I J := by
  obtain ⟨a,b,k⟩ := I
  obtain ⟨c,d,r⟩ := J
  have hint : Hrect false a b c d = ff (b+d)-ff (b+c)-ff (a+d)+ff (a+c) :=
    Hreflected h.left h.2.1.le h'.left h'.right
  simp only [far,reflected,hint]
  ring

end FC.FeeBridge
#print axioms FC.FeeBridge.diag_eq
#print axioms FC.FeeBridge.near_eq
#print axioms FC.FeeBridge.far_eq
