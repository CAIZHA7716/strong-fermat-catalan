import GaussianBridgeJetThree

/-! At positive weight we need a positive valuation bound on an
ordinary derivative. We recover it from a logarithmic coefficient
only after using exact identities, including BC=y⁵ and U³−ω³. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Gauss.Jets
open Jet

variable {K E : Type} [Field K] [Field E] {v : Gauss.Val K}
  {x y z q : ℕ} {a t u ω : K} {c m : ℝ}

def Delta (v : Gauss.Val K) (u a : K) (c : ℝ) : Prop :=
  Eqv v (u^3-a) c ∧ ∀ {E : Type} [Field E] (j : Lift v E), Log j (u^3-a) (-1)

theorem sign_data (ha : a=1 ∨ a= -1) (j : Lift v E) :
    Eqv v a 0 ∧ Diff j a 0 := by
  rcases ha with rfl|rfl
  · exact ⟨one v,d1 j⟩
  · exact ⟨neg1 v,dneg (d1 j) (one v).ge le_rfl⟩

theorem cube_data (hv : At v q) (h3 : q≠3) (j : Lift v E)
    (ht : Eqv v (t^3) 0) (dt : Diff j (t^3) 0) : Eqv v t 0 ∧ Diff j t 0 := by
  have h₃ : Eqv v ((3:ℕ):K) 0 := by simpa [Eqv] using unit_three hv h3
  have h : Eqv v t 0 := by simpa [Eqv] using val_root (by decide : 0<3) ht
  have l : Log j (t^3) 0 := by simpa using dt.log ht
  exact ⟨h,by simpa using (l.root h.ne h₃ le_rfl).diff h.ge⟩

theorem scale_data (hv : At v q) (h2 : q≠2) (ha : a=1 ∨ a= -1) (hc : 1≤c)
    (ht : Eqv v t c) (lt : ∀ {E : Type} [Field E] (j : Lift v E), Log j t (-1))
    (e : (u^3-a)*(1-t)=2*a*t) : Delta v u a c := by
  have hv2 := odd_two hv h2
  have hm : Eqv v (1-t) 0 := (one v).sub ht (by linarith)
  have hva : Eqv v a 0 := by rcases ha with rfl|rfl;exact one v;exact neg1 v
  have hn := (hv2.mul hva).mul ht
  rw [←e] at hn
  have hu : Eqv v (u^3-a) c := by simpa [Eqv] using val_cancel hn hm
  refine ⟨hu,?_⟩
  intro E _ j
  have d2 : Diff j 2 0 := by simpa using ndiff j hv 2
  have dt : Diff j t 0 := ((lt j).diff ht.ge).down (by linarith)
  have dm := (d1 j).sub dt (one v).ge (ht.ge.down (by linarith)) le_rfl
  have la := (sign_data ha j).2.log hva
  have l2a : Log j (2*a) (-1) :=
    ((d2.log hv2).down (by norm_num)).mul (la.down (by norm_num)) hv2.ne hva.ne (by norm_num)
  have lh := l2a.mul (lt j) (mul_ne_zero hv2.ne hva.ne) ht.ne (by norm_num)
  rw [←e,mul_comm] at lh
  exact lh.cancel ((dm.log hm).down (by norm_num)) hm.ne hu.ne (by norm_num)

variable [CharZero K]

theorem active_lr (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (hq : Nat.Prime q) (h2 : q≠2)
    (j : Lift v E) : Log j f.r (-1) := by
  have h₂ := odd_two hv h2
  have h₂' : Eqv v ((2:ℕ):K) 0 := by simpa using h₂
  obtain ⟨nb,nc⟩ := ne_BC hp he f.hi
  have lbc := nlog j hv hq (y^5) hp.2.1
  rw [← bc f.hi he] at lbc
  have h : Log j (B x z f.ι) (-1) ∧ Log j (C x z f.ι) (-1) := by
    rcases separate hp he f.hi hv hq with hb|hc
    · have hB : Eqv v (B x z f.ι) 0 := by unfold Eqv;rw [Gauss.finite v nb,hb]
      have db := (term_data f.hi h₂ le_rfl j hv x z).1
      have lb : Log j (B x z f.ι) (-1) := (db.log hB).down (by norm_num)
      exact ⟨lb,lbc.cancel lb nb nc (by norm_num)⟩
    · have hC : Eqv v (C x z f.ι) 0 := by unfold Eqv;rw [Gauss.finite v nc,hc]
      have lc : Log j (C x z f.ι) (-1) := (logC j f hv h₂ le_rfl hC).down (by norm_num)
      rw [mul_comm] at lbc
      exact ⟨lbc.cancel lc nc nb (by norm_num),lc⟩
  have nr : f.r≠0 := by
    have hr : Eqv v f.r ((ord v (B x z f.ι)-ord v (C x z f.ι))/2) := val_r hp he f v
    exact hr.ne
  have ls : Log j (f.r^2) (-1) := by
    rw [(eq_div_iff nc).mpr f.hf,← neg_one_mul]
    exact (((log_neg1 j).down (by norm_num)).mul h.1 (neg_ne_zero.mpr one_ne_zero) nb
      (by norm_num)).div h.2 (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) nb) nc (by norm_num)
  simpa using ls.root nr h₂' (by norm_num)

theorem short_delta (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (hq : Nat.Prime q) (h2 : q≠2)
    (hb : ord v (B x z f.ι)=m) (hm : 5≤m) : Delta v f.U 1 (m/2) := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have hc := (separate hp he f.hi hv hq).resolve_left (by linarith only [hb,hm])
  have hr : Eqv v f.r (m/2) := by unfold Eqv;rw [val_r hp he f v,hb,hc,sub_zero]
  exact scale_data hv h2 (Or.inl rfl) (by linarith) hr (fun j => active_lr hp he f hv hq h2 j)
    (by linear_combination f.eqn hz)

theorem long_delta (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (hq : Nat.Prime q) (h2 : q≠2)
    (hc : ord v (C x z f.ι)=m) (hm : 5≤m) : Delta v f.U (-1) (m/2) := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have hb := (separate hp he f.hi hv hq).resolve_right (by linarith only [hc,hm])
  have hr : Eqv v f.r (-(m/2)) := by
    unfold Eqv;rw [val_r hp he f v,hb,hc,zero_sub,neg_div]
  have hi : Eqv v f.r⁻¹ (m/2) := by simpa using hr.inv
  refine scale_data hv h2 (Or.inr rfl) (by linarith) hi
    (fun j => (active_lr hp he f hv hq h2 j).inv hr.ne (by norm_num)) ?_
  field_simp [hr.ne]
  linear_combination -f.eqn hz

end FC.Fibre.Gauss.Jets
#print axioms FC.Fibre.Gauss.Jets.short_delta
#print axioms FC.Fibre.Gauss.Jets.long_delta
