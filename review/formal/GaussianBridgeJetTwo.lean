import GaussianBridgeJetBase

/-! The local normalized line at two. The identity for r² and the
repeated denominator in U³ retain a factor of two in the first jet. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Gauss
open Jet

namespace Jets
variable {K E : Type} [Field K] [Field E] {v : Gauss.Val K}
  {x y z q : ℕ} {a b : K} {d : ℝ}

theorem units [CharZero K] (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (h : ¬q∣y^5) :
    Eqv v (B x z f.ι) 0 ∧ Eqv v (C x z f.ι) 0 ∧ Eqv v f.r 0 := by
  obtain ⟨hb,hc⟩ := units_BC hp he f.hi hv h
  obtain ⟨nb,nc⟩ := ne_BC hp he f.hi
  unfold Eqv
  rw [Gauss.finite v nb,Gauss.finite v nc,val_r hp he f v,hb,hc]
  norm_num

theorem two_val (hv : At v 2) : Eqv v 2 1 := by
  simpa only [ite_true,Eqv] using val_two hv

theorem two_denom (hv : At v 2) : Eqv v ((2:ℕ):K) 1 := by simpa using two_val hv
theorem three_unit (hv : At v 2) : Eqv v ((3:ℕ):K) 0 := by
  simpa [Eqv] using unit_three hv (by decide)

theorem logC (j : Lift v E) (f : Frame K x z) (hv : At v q) (h2 : Eqv v 2 d)
    (hd : 0≤d) (hc : Eqv v (C x z f.ι) 0) : Log j (C x z f.ι) (-d) := by
  simpa using (term_data f.hi h2 hd j hv x z).2.log hc

variable [CharZero K]

theorem U3 (f : Frame K x z) (hz : 0<z) : f.U^3=(1+f.r)/(1-f.r) :=
  (eq_div_iff (f.signs hz).2).mpr (f.eqn hz)

theorem U3prod (f : Frame K x z) (hz : 0<z) :
    f.U^3*((1-f.r)^2*C x z f.ι)=2*(z:K)^3 := by
  rw [← f.product,← f.eqn hz]
  ring

theorem d_r2 (j : Lift v E) (f : Frame K x z) (hv : At v 2) (hz : 0<z)
    (hc : Eqv v (C x z f.ι) 0) (hr : Eqv v f.r 0) : Diff j f.r (-1) := by
  have h2 := two_val hv
  have hz' : Ge v ((z:K)^3) 0 := by rw [← Nat.cast_pow];exact nge hv _
  have hA : Ge v (2*(z:K)^3) 1 := by simpa using h2.ge.mul hz'
  have hn : 2*(z:K)^3≠0 := mul_ne_zero h2.ne (pow_ne_zero _ (by exact_mod_cast hz.ne'))
  have ha : Ge v (2*(z:K)^3/C x z f.ι) 1 := by
    rw [div_eq_mul_inv]
    simpa using hA.mul hc.inv.ge
  have lA := (logA j hv Nat.prime_two hz).div (logC j f hv h2 (by norm_num) hc)
    hn hc.ne (by norm_num)
  have da : Diff j (2*(z:K)^3/C x z f.ι) 0 := by simpa using lA.diff ha
  have hs : f.r^2=1-2*(z:K)^3/C x z f.ι := by
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,div_eq_iff hc.ne,← f.product]
    ring
  have ds : Diff j (f.r^2) 0 := by
    rw [hs]
    exact (d1 j).sub da (one v).ge (ha.down (by norm_num)) le_rfl
  have ls : Log j (f.r^2) 0 := by simpa using ds.log (hr.pow 2)
  simpa using (ls.root hr.ne (two_denom hv) le_rfl).diff hr.ge

theorem chart_a (f : Frame K x z) (hz : 0<z) (ha : Eqv v f.a 0)
    (hb : Ge v f.b 0) (hd : ∀ {E : Type} [Field E] (j : Lift v E), Diff j (f.b/f.a) (-d)) :
    Chart f v d := by
  refine ⟨f.b/f.a,ge_div hb ha,Or.inl ⟨?_,?_⟩,hd⟩
  · rw [f.X_eq hz];exact mul_ne_zero (f.m_ne hz) ha.ne
  · rw [f.X_eq hz,f.Y_eq hz,mul_comm f.m f.a,← mul_assoc,div_mul_cancel₀ _ ha.ne,mul_comm]

omit [CharZero K] in
theorem lineB (f : Frame K x z) (ht : Ge v f.U 0) : Ge v f.b 0 := by
  have hζ : Eqv v f.ζ 0 := val_zeta v f.hz
  exact hζ.ge.sub (by simpa using (hζ.pow 2).ge.mul ht)

theorem chart_unit (f : Frame K x z) (hz : 0<z) (hv : At v q) (h3 : q≠3)
    (hd : 0≤d) (ht : Ge v f.U 0)
    (dt : ∀ {E : Type} [Field E] (j : Lift v E), Diff j f.U (-d)) :
    Chart f v d := by
  have hζ : Eqv v f.ζ 0 := val_zeta v f.hz
  have hζ' : Eqv v (f.ζ^2) 0 := by simpa using hζ.pow 2
  have hh : -d≤0 := by linarith only [hd]
  have da : ∀ {E : Type} [Field E] (j : Lift v E), Diff j f.a (-d) :=
    fun j => ((d1 j).down hh).sub (dt j) (one v).ge ht hh
  have db : ∀ {E : Type} [Field E] (j : Lift v E), Diff j f.b (-d) := by
    intro E _ j
    have e : f.ζ^3=1 := by linear_combination (f.ζ-1)*f.hz
    have h3' : Eqv v ((3:ℕ):K) 0 := by simpa [Eqv] using unit_three hv h3
    have l3 : Log j (f.ζ^3) 0 := by rw [e];exact log_one j
    have dζ : Diff j f.ζ (-d) := ((l3.root hζ.ne h3' le_rfl).diff hζ.ge).down (by linarith)
    have dζ' : Diff j (f.ζ^2) (-d) := by
      rw [sq];exact dmul dζ dζ hζ.ge hζ.ge hh
    exact dζ.sub (dmul dζ' (dt j) hζ'.ge ht hh) hζ.ge (by simpa using hζ'.ge.mul ht) hh
  have ha : Ge v f.a 0 := (one v).ge.sub ht
  have hb := lineB f ht
  by_cases ha' : Eqv v f.a 0
  · exact chart_a f hz ha' hb (fun j => ddiv (db j) (da j) hb ha' hh)
  have hu : v f.U=↑(0:ℝ) := by
    have hs : ↑(0:ℝ)<v f.a := lt_of_le_of_ne ha (Ne.symm ha')
    rw [show f.U=1-f.a by unfold Frame.a;ring,
      v.map_sub_eq_of_lt_left (lt_of_eq_of_lt (one v) hs)]
    exact one v
  have hb' : Eqv v f.b 0 := by
    have hm : min (v f.a) (v f.b)=↑(0:ℝ) := unit_line hv h3 f.hz hu
    rcases min_choice (v f.a) (v f.b) with h|h
    · exact (ha' (h.symm.trans hm)).elim
    · exact h.symm.trans hm
  refine ⟨f.a/f.b,ge_div ha hb',Or.inr ⟨?_,?_⟩,
    fun j => ddiv (da j) (db j) ha hb' hh⟩
  · rw [f.Y_eq hz];exact mul_ne_zero (f.m_ne hz) hb'.ne
  · rw [f.X_eq hz,f.Y_eq hz,mul_comm f.m f.b,← mul_assoc,div_mul_cancel₀ _ hb'.ne,mul_comm]

theorem two_half (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v 2)
    (h : ord v (1+f.r)=1/2 ∧ ord v (1-f.r)=1/2) : Chart f v 1 := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  obtain ⟨_,hc,hr⟩ := units hp he f hv (Sums.six_orders hp he).1
  have ha : Eqv v (1+f.r) (1/2) := by
    unfold Eqv;rw [Gauss.finite v (f.signs hz).1,h.1]
  have hb : Eqv v (1-f.r) (1/2) := by
    unfold Eqv;rw [Gauss.finite v (f.signs hz).2,h.2]
  have ht3 : Eqv v (f.U^3) 0 := by rw [U3 f hz];simpa using ha.div hb
  have ht : Eqv v f.U 0 := by
    simpa [Eqv] using val_root (by decide : 0<3) ht3
  refine chart_unit f hz hv (by decide) (by norm_num) ht.ge ?_
  intro E _ j
  have h2 := two_val hv
  have dn : Diff j 2 0 := by simpa using ndiff j hv 2
  have dr := d_r2 j f hv hz hc hr
  have db := ((d1 j).down (by norm_num : (-1:ℝ)≤0)).sub dr (one v).ge hr.ge (by norm_num)
  have eq : 1+f.U^3=2/(1-f.r) := by
    rw [eq_div_iff hb.ne];linear_combination f.eqn hz
  have ht' : Eqv v (1+f.U^3) (1/2) := by
    rw [eq,←show (1:ℝ)-1/2=1/2 by norm_num];exact h2.div hb
  have lt' : Log j (1+f.U^3) (-(3/2)) := by
    rw [eq]
    exact ((dn.log h2).down (by norm_num)).div ((db.log hb).down (by norm_num))
      h2.ne hb.ne (by norm_num)
  have dt' : Diff j (1+f.U^3) (-1) := (lt'.diff ht'.ge).down (by norm_num)
  have dt3 : Diff j (f.U^3) (-1) := by
    have he' := dt'.sub ((d1 j).down (by norm_num)) (ht'.ge.down (by norm_num))
      (one v).ge (by norm_num)
    simpa using he'
  have lt3 : Log j (f.U^3) (-1) := by simpa using dt3.log ht3
  simpa using (lt3.root ht.ne (three_unit hv) (by norm_num)).diff ht.ge

theorem two_deep_side (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v 2)
    (h : ord v (1-f.r)=1 ∧ 3≤ord v (1+f.r)) : Chart f v (1/3) := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  obtain ⟨_,hc,hr⟩ := units hp he f hv (Sums.six_orders hp he).1
  have ha : Eqv v (1+f.r) (ord v (1+f.r)) := Gauss.finite v (f.signs hz).1
  have hb : Eqv v (1-f.r) 1 := by
    unfold Eqv;rw [Gauss.finite v (f.signs hz).2,h.1]
  have ht3 : Eqv v (f.U^3) (ord v (1+f.r)-1) := by rw [U3 f hz];exact ha.div hb
  have ht : Eqv v f.U ((ord v (1+f.r)-1)/3) := by
    simpa [Eqv] using val_root (by decide : 0<3) ht3
  have ht' : Ge v f.U (2/3) := ht.ge.down (by linarith only [h.2])
  refine chart_unit f hz hv (by decide) (by norm_num) (ht'.down (by norm_num)) ?_
  intro E _ j
  have h2 := two_val hv
  have dr := d_r2 j f hv hz hc hr
  have db := ((d1 j).down (by norm_num : (-1:ℝ)≤0)).sub dr (one v).ge hr.ge (by norm_num)
  have lb2 : Log j ((1-f.r)^2) (-1) :=
    ((db.log hb).pow hb.ne (two_denom hv) (by norm_num)).down (by norm_num)
  have lbc := lb2.mul (logC j f hv h2 (by norm_num) hc) (pow_ne_zero _ hb.ne)
    hc.ne (by norm_num)
  have lA := logA j hv Nat.prime_two hz
  rw [← U3prod f hz,mul_comm] at lA
  have lt3 := lA.cancel lbc (mul_ne_zero (pow_ne_zero _ hb.ne) hc.ne) ht3.ne (by norm_num)
  exact ((lt3.root ht.ne (three_unit hv) (by norm_num)).diff ht').down (by norm_num)

theorem two_deep (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v 2)
    (h : (ord v (1+f.r)=1 ∧ 3≤ord v (1-f.r)) ∨
         (ord v (1-f.r)=1 ∧ 3≤ord v (1+f.r))) : Chart f v (1/3) := by
  rcases h with h|h
  · apply chart_flip f
    apply two_deep_side hp he _ hv
    simpa only [Frame.flip,sub_neg_eq_add,←sub_eq_add_neg] using h
  · exact two_deep_side hp he f hv h

end Jets
end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.Jets.two_half
#print axioms FC.Fibre.Gauss.Jets.two_deep
