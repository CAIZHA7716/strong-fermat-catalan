import DyadicLow
import JetPowers

/-! First-coefficient estimates at 2, for v₂(B) equal to 0 or 3. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Jet
variable {K E : Type} [Field K] [Field E] {v : Val K} {j : Lift v E}
    {T J x : K} {d m : ℝ}

theorem Eqv.unit_root {n : ℕ} (h : Eqv v (x^n) 0) (hn : 0<n) :
    Eqv v x 0 := by simpa only [zero_div] using h.root hn

theorem Diff.pull_unit {n : ℕ} (h : Diff j (x^n) d) (hx : Eqv v (x^n) 0)
    (hn : Eqv v (n:K) 0) (hn' : 0<n) (hd : d≤0) : Diff j x d := by
  have hv := hx.unit_root hn'
  have hl := (h.log hx).root hv.ne hn (by linarith)
  exact (hl.diff hv.ge).down (by linarith)

variable [CharZero K]

theorem dyadic_zero_T (s : Scale v 1 0) (r : RationalLaw j)
    (hf : Poles.fibre (T^2) J) (hj : Eqv v J 0)
    (ha : Eqv v (1-J) (2*m)) (hm : 1≤m) (hl : Log j (1-J) 0) :
    Diff j T (-1) := by
  have ht := (fibre_unit s hf hj le_rfl).unit_root (by decide)
  have he := eta_square ht.ne hf
  rw [← he] at ha hl
  have hv := (ha.root (by decide)).shift (show 2*m/((2:ℕ):ℝ)=m by norm_num)
  have hl' := hl.root hv.ne (show Eqv v ((2:ℕ):K) 1 by simpa using s.two) le_rfl
  have hd : Diff j (eta T) 0 := (hl'.diff hv.ge).down (by linarith)
  have hw := dyadic_centre s hf hj le_rfl (by norm_num)
  have hx := (sign_shallow hw s.two (by norm_num)).1.shift
    (show ((6:ℝ)+0)/4/2=3/4 by norm_num)
  have h := zero_log s r ht hx (hv.ge.down hm) hd
  have h' := (h.reg hx (by norm_num) (show (-1:ℝ)≤3/4+ -(7/4) by norm_num)).add
    (reg_one j (by norm_num)) (by norm_num)
  rw [sub_add_cancel] at h'
  exact h'.2

theorem dyadic_three_near (s : Scale v 1 0) (r : RationalLaw j)
    (hf : Poles.fibre (T^2) J) (hj : Eqv v J 3) (hl : Log j J (-1))
    (ht : Eqv v T 0) (hx : Eqv v (T-1) (5/4)) : Diff j T (-(1/2)) := by
  obtain ⟨hh,he⟩ := half_shift s ht hx
  have hD := half_diff s ht hx hf hj hl r
  have h := three_log s r ht hh he hD
  have H₂ : Log j 2 (-1) := by simpa only [Rat.cast_ofNat] using r 2 (by norm_num)
  have h₀ : Reg j (2*shift2 T) (-(1/2)) := h.polyTerm hh H₂ s.two
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h' := (reg_one j (by norm_num)).add h₀ (by norm_num)
  rw [recover_T] at h'
  exact h'.2

theorem dyadic_three_T (s : Scale v 1 0) (r : RationalLaw j)
    (hf : Poles.fibre (T^2) J) (hj : Eqv v J 3) (hl : Log j J (-1)) :
    Diff j T (-(1/2)) := by
  have ht := (fibre_unit s hf hj (by norm_num)).unit_root (by decide)
  have hw := dyadic_centre s hf hj (by norm_num) (by norm_num)
  rcases sign_deep hw s.two (by norm_num) with ⟨h,_⟩|⟨_,h⟩
  · exact dyadic_three_near s r hf hj hl ht (h.shift (by norm_num))
  have hf' : Poles.fibre ((-T)^2) J := by rw [neg_sq];exact hf
  have h' : Eqv v (-T-1) (5/4) := by rw [show -T-1= -(T+1) by ring];exact h.neg.shift (by norm_num)
  have hd := dyadic_three_near s r hf' hj hl ht.neg h'
  simpa only [neg_neg] using hd.neg ht.neg.ge (by norm_num)

theorem dyadic_zero (s : Scale v 1 0) (r : RationalLaw j)
    (hf : Poles.fibre (x^6) J) (hj : Eqv v J 0)
    (ha : Eqv v (1-J) (2*m)) (hm : 1≤m) (hl : Log j (1-J) 0) :
    Diff j x (-1) := by
  rw [show x^6=(x^3)^2 from pow_mul x 3 2] at hf
  exact (dyadic_zero_T s r hf hj ha hm hl).pull_unit
    ((fibre_unit s hf hj le_rfl).unit_root (by decide))
    (by simpa using s.three) (by decide) (by norm_num)

theorem dyadic_three (s : Scale v 1 0) (r : RationalLaw j)
    (hf : Poles.fibre (x^6) J) (hj : Eqv v J 3) (hl : Log j J (-1)) :
    Diff j x (-(1/2)) := by
  rw [show x^6=(x^3)^2 from pow_mul x 3 2] at hf
  exact (dyadic_three_T s r hf hj hl).pull_unit
    ((fibre_unit s hf hj (by norm_num)).unit_root (by decide))
    (by simpa using s.three) (by decide) (by norm_num)

end FC.Jet
#print axioms FC.Jet.dyadic_zero
#print axioms FC.Jet.dyadic_three
