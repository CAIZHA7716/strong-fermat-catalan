import ATGFrame

/-! H, equations E1gain and E1opposite for a single constant mark.
Here w is the actual flag weight. The column template measures
valuations and shifts in units of log q. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.H
open Real Jet Gain Set MeasureTheory FeeBridge

variable {q : ℕ} (P : Profile) (t : Positive.Template q)

def pivot (w z : ℝ) (k : ℤ) (j : ℕ) :=
  lg q * (t.column P).read z k.toNat j (z*w/lg q)

def layers (w z : ℝ) := ∑' k : ℤ,
  (q:ℝ)^(-k) * ∑ j∈Finset.range (Zero.orderAt P ((q:ℝ)^k*z)), pivot P t w z k j

def D₀ (w : ℝ) := ∫ z in Ico (1:ℝ) q, layers P t w z/z^2

def C₀ (q : ℕ) := lg q * ∑' k : ℕ,
  ∫ z in Ioi (0:ℝ), ((Zero.orderAt P z:ℝ)*Zero.orderAt P (z/(q:ℝ)^(k+1)))/z^2

def gain (w : ℝ) := D₀ P t w-C₀ P q/2

def mark (h : ℝ) := ∫ z in Ioi (0:ℝ), (Zero.orderAt P z:ℝ)*h/z^2

def opposite := (∫ z in quad,
  ((Zero.orderAt P z.1:ℝ)*Zero.orderAt P z.2)/((z.1+z.2)*z.1*z.2) ∂sq)/4

theorem layers_eq (hq : q.Prime) (u z : ℝ) :
    layers P t (u*lg q) z=lg q*(t.column P).value u z := by
  have hq' : 0<lg q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h : z*(u*lg q)/lg q=u*z := by field_simp
  rw [layers,Positive.Column.value,←tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [pivot,h,←Finset.mul_sum,Positive.Column.term,zpow_neg]
  ring

theorem D₀_eq (hq : q.Prime) (u : ℝ) :
    D₀ P t (u*lg q)=(t.column P).amount u*lg q := by
  have h : (1:ℝ)≤q := by exact_mod_cast hq.one_lt.le
  unfold D₀ Positive.Column.amount
  simp_rw [layers_eq P t hq,mul_div_assoc]
  rw [integral_Ico_eq_integral_Ioc,MeasureTheory.integral_const_mul,
    intervalIntegral.integral_of_le h,mul_comm]

theorem C₀_eq (q : ℕ) : C₀ P q=oneCharge (rev P) q := by
  rw [C₀,oneCharge,mul_comm]
  simp only [Hcontact,order_eq,Nat.cast_pow]

theorem gain_eq (hq : q.Prime) (u : ℝ) :
    gain P t (u*lg q)=(t.column P).amount u*lg q-oneCharge (rev P) q/2 := by
  rw [gain,D₀_eq P t hq,C₀_eq]

theorem mark_eq (h : ℝ) : mark P h=R (rev P)*h := by
  rw [mark,R,←MeasureTheory.integral_mul_const]
  simp_rw [order_eq]
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem opposite_eq : opposite P=signedReflection (rev P) (fun _ => 1) := by
  rw [opposite,signedReflection]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [one_mul,whole,order_eq,Hdensity,kernel,Bool.false_eq_true,ite_false,
    div_eq_mul_inv,mul_inv_rev]
  ring

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.D₀_eq
#print axioms FC.Fibre.ATG.H.C₀_eq
#print axioms FC.Fibre.ATG.H.mark_eq
#print axioms FC.Fibre.ATG.H.opposite_eq
