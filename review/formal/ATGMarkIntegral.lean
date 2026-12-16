import ATGGlobalProfile

/-! Exact normalization of the cost of a single-column reading.
For support [1,5), only the contacts with z/q and z/q² occur. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.H
open Jet FC.Positive MeasureTheory Set FeeBridge
variable {P : Gain.Profile} {p : ℝ}

def bill (P : Gain.Profile) (p c u z : ℝ) :=
  (Zero.orderAt P z:ℝ)*((Zero.orderAt P (z/p):ℝ)+Zero.orderAt P (z/p^2)+c+z*u/2)

def billSum (P : Gain.Profile) (p c u : ℝ) :=
  Hcontact (rev P) p+Hcontact (rev P) (p^2)+c*R (rev P)+u*Choice.massB P/2

theorem contacts_two (hs : Supported P) {q : ℕ} (hq : q.Prime) :
    oneCharge (rev P) q =
      (Hcontact (rev P) q + Hcontact (rev P) ((q:ℝ)^2))*lg q := by
  rw [oneCharge,tsum_eq_sum (s:=({0,1} : Finset ℕ))]
  · norm_num
  intro k hk
  have hn : 5≤q^(k+1) := by
    simp at hk
    exact (show 5≤2^3 by decide).trans ((pow_le_pow_left₀ (Nat.zero_le _) hq.two_le 3).trans
      (pow_le_pow_right₀ (Nat.one_le_of_lt hq.one_lt) (by omega)))
  have hp : (5:ℝ)≤((q^(k+1) : ℕ):ℝ) := by exact_mod_cast hn
  have h := (supported hs).good
  rw [contact_eval h (by linarith : 0<((q^(k+1) : ℕ):ℝ))]
  exact allpairs_zero fun I hi J hj => scalar_vanish (h I hi) (h J hj) hp

theorem contact_integrable (hs : Supported P) (hp : 0<p) :
    IntegrableOn (fun z => orderAt (rev P) z * orderAt (rev P) (z/p)/z^2)
      (Ioi (0:ℝ)) volume := by
  have h := (supported hs).good
  have h1 := pair_integral (fun I J => pairScalar I J p) (fun I J => scalar I J p)
    (L:=rev P) (fun I hi J hj => pairScalar_eval (h I hi) (h J hj) hp)
  simpa only [IntegrableOn,pairScalar,div_eq_mul_inv,← order_mul] using h1.1

theorem bill_eval (hs : Supported P) (hp : 0<p) (c u : ℝ) :
    Evaluates (volume.restrict (Ioi (0:ℝ))) (fun z => bill P p c u z/z^2)
      (billSum P p c u) := by
  let L := rev P
  have eq : (fun z => bill P p c u z/z^2) =
      fun z => orderAt L z * orderAt L (z/p)/z^2 +
        orderAt L z * orderAt L (z/p^2)/z^2 +
        c*(orderAt L z/z^2) + (u/2)*((Zero.orderAt P z:ℝ)/z) := by
    funext z
    simp only [L,order_eq,bill]
    by_cases hz : z=0
    · simp [hz]
    field_simp
  have h₁ := contact_integrable hs hp
  have h₂ := contact_integrable hs (pow_pos hp 2)
  have h₃ := (R_eval (supported hs).good).1.const_mul c
  have h₄ := (massB_eval hs).1.const_mul (u/2)
  rw [eq]
  refine ⟨((h₁.add h₂).add h₃).add h₄,?_⟩
  erw [integral_add ((h₁.add h₂).add h₃) h₄,integral_add (h₁.add h₂) h₃,
    integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  unfold billSum Hcontact R Choice.massB
  ring

theorem bill_zero (hs : Supported P) (hp : 2≤p) (c u z : ℝ) (hz : z∉Ico 1 (p^3)) :
    bill P p c u z/z^2=0 := by
  have ho : z<1 ∨ 5≤z := by
    by_cases h : z<1
    · exact .inl h
    exact .inr ((FC.Positive.cube hp).trans (le_of_not_gt fun hy => hz ⟨le_of_not_gt h,hy⟩))
  simp [bill,outside hs ho]

theorem bill_all (hs : Supported P) (hp : 2≤p) (c u : ℝ) :
    Evaluates volume (fun z => bill P p c u z/z^2) (billSum P p c u) := by
  have hz (z : ℝ) (h : z∉Ioi (0:ℝ)) : bill P p c u z/z^2=0 :=
    bill_zero hs hp c u z (fun he => h (zero_lt_one.trans_le he.1))
  have he := bill_eval hs (by linarith : 0<p) c u
  have eq : (Ioi (0:ℝ)).indicator (fun z => bill P p c u z/z^2) =
      (fun z => bill P p c u z/z^2) := by
    funext z
    by_cases h : z∈Ioi (0:ℝ)
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h]
    exact (hz z h).symm
  refine ⟨eq ▸ (show IntegrableOn _ _ _ from he.1).integrable_indicator measurableSet_Ioi,?_⟩
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact he.2

def bandBill (P : Gain.Profile) (p c u z : ℝ) :=
  (bill P p c u z + bill P p c u (p*z)/p + bill P p c u (p^2*z)/p^2)/z^2

theorem bandBill_eval (hs : Supported P) (hp : 2≤p) (c u : ℝ) :
    IntervalIntegrable (bandBill P p c u) volume 1 p ∧
    (∫ z in (1:ℝ)..p,bandBill P p c u z)=billSum P p c u := by
  have hp0 : 0<p := by linarith
  let f := fun z => bill P p c u z/z^2
  have eq : bandBill P p c u = fun z => f z + lift f p z + lift f (p^2) z := by
    funext z
    unfold bandBill f lift
    by_cases hz : z=0
    · simp [hz]
    field_simp
  have ha := bill_all hs hp c u
  have hi := ha.1
  have h₀ := hi.intervalIntegrable (a:=1) (b:=p)
  have h₁ := lifted (p:=p) hi hp0
  have h₂ := lifted (p:=p) hi (pow_pos hp0 2)
  rw [eq]
  refine ⟨(h₀.add h₁.1).add h₂.1,?_⟩
  rw [intervalIntegral.integral_add (h₀.add h₁.1) h₂.1,
    intervalIntegral.integral_add h₀ h₁.1,h₁.2,h₂.2,
    ←pow_two,←pow_succ,intervalIntegral.integral_add_adjacent_intervals h₀ hi.intervalIntegrable,
    intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]
  have hp3 := FC.Positive.cube hp
  rw [intervalIntegral.integral_of_le (by linarith : (1:ℝ)≤p^3),integral_Ioc_eq_integral_Ioo,
    ←integral_Ico_eq_integral_Ioo,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact ha.2
  exact bill_zero hs hp c u

end FC.Fibre.ATG.H
#print axioms FC.Fibre.ATG.H.contacts_two
#print axioms FC.Fibre.ATG.H.bandBill_eval
