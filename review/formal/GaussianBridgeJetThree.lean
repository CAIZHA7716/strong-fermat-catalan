import GaussianBridgeJetTwo

/-! At an odd place with both B,C units we may exchange l,m and
square the cube root of unity. The line is unchanged. The factor
ζ−ζ² then gains half a unit at three compared to the raw derivative. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace FC.Fibre.Gauss
open Jet

namespace Jets
variable {K E : Type} [Field K] [Field E] {v : Gauss.Val K}
  {x y z q : ℕ} {d : ℝ}

theorem odd_two (hv : At v q) (h2 : q≠2) : Eqv v 2 0 := by
  simpa [Eqv,h2] using val_two hv

theorem odd_side (f : Frame K x z) (h2 : Eqv v 2 0) (hr : Eqv v f.r 0) :
    Eqv v (1-f.r) 0 ∨ Eqv v (1-f.flip.r) 0 := by
  by_cases e : Eqv v (1-f.r) 0
  · exact Or.inl e
  right
  have hg : Ge v (1-f.r) 0 := (one v).ge.sub hr.ge
  have hl : v 2<v (1-f.r) := lt_of_eq_of_lt h2 (lt_of_le_of_ne hg (Ne.symm e))
  change Eqv v (1- -f.r) 0
  rw [show 1- -f.r=2-(1-f.r) by ring]
  exact (v.map_sub_eq_of_lt_left hl).trans h2

theorem odd_dr (j : Lift v E) (f : Frame K x z) (hv : At v q)
    (h2 : Eqv v 2 0) (hb : Eqv v (B x z f.ι) 0) (hc : Eqv v (C x z f.ι) 0)
    (hr : Eqv v f.r 0) : Diff j f.r 0 := by
  obtain ⟨db,_⟩ := term_data f.hi h2 le_rfl j hv x z
  have dm : Diff j (-B x z f.ι) 0 := by simpa using dneg db hb.ge (by norm_num)
  have hnb : Eqv v (-B x z f.ι) 0 := by unfold Eqv;rw [v.map_neg];exact hb
  have ls : Log j (f.r^2) 0 := by
    rw [(eq_div_iff hc.ne).mpr f.hf]
    exact ((dm.log hnb).down (by norm_num)).div ((logC j f hv h2 le_rfl hc).down (by norm_num))
      hnb.ne hc.ne le_rfl
  have h2' : Eqv v ((2:ℕ):K) 0 := by simpa using h2
  simpa using (ls.root hr.ne h2' le_rfl).diff hr.ge

variable [CharZero K]

theorem odd_U (f : Frame K x z) (hz : 0<z) (hv : At v q) (h2 : Eqv v 2 0)
    (hc : Eqv v (C x z f.ι) 0) (hm : Eqv v (1-f.r) 0) :
    Eqv v f.U (z.factorization q:ℝ) := by
  have hs : Eqv v (2*(z:K)^3) (0+3*(z.factorization q:ℝ)) := by
    have hZ : Eqv v (z:K) (z.factorization q:ℝ) := hv _ hz
    simpa using h2.mul (hZ.pow 3)
  rw [← U3prod f hz] at hs
  have ht := val_cancel hs ((hm.pow 2).mul hc)
  have hh := val_root (by decide : 0<3) ht
  unfold Eqv
  convert hh using 2
  push_cast
  ring

theorem odd_a (f : Frame K x z) (hz : 0<z) (h2 : Eqv v 2 0)
    (hr : Eqv v f.r 0) (hm : Eqv v (1-f.r) 0) (ht : Ge v f.U 0) :
    Eqv v f.a 0 := by
  have hp : Eqv v ((1-f.U^3)*(1-f.r)) 0 := by
    have e : (1-f.U^3)*(1-f.r)= -(2*f.r) := by linear_combination -f.eqn hz
    unfold Eqv;rw [e,v.map_neg]
    simpa [Eqv] using h2.mul hr
  have h3 : v (1-f.U^3)=↑(0:ℝ) := by simpa using val_cancel hp hm
  have hq : Ge v (1+f.U+f.U^2) 0 :=
    ((one v).ge.add ht).add (by rw [sq];simpa using ht.mul ht)
  have h : min (v (1-f.U^3)) (v f.a) = v f.a := by
    have hm' : v f.a ≤ v (1-f.U^3) := by
      rw [show 1-f.U^3=f.a*(1+f.U+f.U^2) by unfold Frame.a;ring,v.map_mul]
      exact le_add_of_nonneg_right hq
    exact min_eq_right hm'
  rw [h3,min_eq_left (show ↑(0:ℝ)≤v f.a from (one v).ge.sub ht)] at h
  exact h.symm

theorem odd_DU (j : Lift v E) (f : Frame K x z) (hz : 0<z)
    (hv : At v q) (hq : Nat.Prime q) (h2 : Eqv v 2 0) (h3 : Eqv v ((3:ℕ):K) d)
    (hb : Eqv v (B x z f.ι) 0) (hc : Eqv v (C x z f.ι) 0) (hr : Eqv v f.r 0)
    (hm : Eqv v (1-f.r) 0) : Diff j f.U (-d) := by
  have ht := odd_U f hz hv h2 hc hm
  have dr := odd_dr j f hv h2 hb hc hr
  have dm := (d1 j).sub dr (one v).ge hr.ge le_rfl
  rcases (z.factorization q).eq_zero_or_pos with hk|hk
  · have dt3 : Diff j (f.U^3) 0 := by
      rw [U3 f hz]
      exact ddiv (dadd (d1 j) dr (one v).ge hr.ge le_rfl) dm ((one v).ge.add hr.ge) hm le_rfl
    rw [hk,Nat.cast_zero] at ht
    have lt3 : Log j (f.U^3) 0 := by simpa using dt3.log (ht.pow 3)
    simpa using (lt3.root ht.ne h3 le_rfl).diff ht.ge
  · have h1 : (1:ℝ)≤(z.factorization q:ℝ) := by exact_mod_cast hk
    have lm : Log j (1-f.r) 0 := by simpa using dm.log hm
    have lm2 : Log j ((1-f.r)^2) 0 := by
      rw [sq];exact lm.mul lm hm.ne hm.ne le_rfl
    have lbc : Log j ((1-f.r)^2*C x z f.ι) 0 :=
      lm2.mul ((logC j f hv h2 le_rfl hc).down (by norm_num)) (pow_ne_zero _ hm.ne) hc.ne le_rfl
    have lA := logA j hv hq hz
    rw [← U3prod f hz,mul_comm] at lA
    have lt3 := lA.cancel (lbc.down (by norm_num))
      (mul_ne_zero (pow_ne_zero _ hm.ne) hc.ne) (pow_ne_zero _ ht.ne) (by norm_num)
    exact ((lt3.root ht.ne h3 (by norm_num)).diff ht.ge).down (by linarith only [h1])

omit [CharZero K] in
theorem three_val (hv : At v 3) : Eqv v ((3:ℕ):K) 1 := by
  unfold Eqv
  rw [hv _ (by decide),Nat.prime_three.factorization,Finsupp.single_apply,ite_eq_left rfl,
    Nat.cast_one]

omit [CharZero K] in
theorem three_gap (j : Lift v E) (f : Frame K x z) (hv : At v 3) :
    Eqv v (f.ζ-f.ζ^2) (1/2) ∧ Log j (f.ζ-f.ζ^2) (-1) := by
  have h2 : Eqv v ((2:ℕ):K) 0 := by simpa using odd_two hv (by decide)
  have h3 : Eqv v (3:K) 1 := by simpa using three_val hv
  have e : (f.ζ-f.ζ^2)^2= -3 := by linear_combination (f.ζ^2-3*f.ζ+3)*f.hz
  have h : Eqv v (-3) 1 := by unfold Eqv; rw [v.map_neg];exact h3
  have hs : Eqv v ((f.ζ-f.ζ^2)^2) 1 := by rw [e];exact h
  have hg : Eqv v (f.ζ-f.ζ^2) (1/2) := by
    simpa [Eqv] using val_root (by decide : 0<2) hs
  have d3 : Diff j 3 0 := by simpa using ndiff j hv 3
  have ds : Diff j ((f.ζ-f.ζ^2)^2) 0 := by
    rw [e];exact dneg d3 (h3.ge.down (by norm_num)) le_rfl
  exact ⟨hg,((ds.log hs).root hg.ne h2 (by norm_num)).down (by norm_num)⟩

theorem three_side (f : Frame K x z) (hz : 0<z) (hv : At v 3)
    (hb : Eqv v (B x z f.ι) 0) (hc : Eqv v (C x z f.ι) 0) (hr : Eqv v f.r 0)
    (hm : Eqv v (1-f.r) 0) : Chart f v (1/2) := by
  have h2 := odd_two hv (by decide)
  have ht : Ge v f.U 0 := (odd_U f hz hv h2 hc hm).ge.down (by positivity)
  have ha := odd_a f hz h2 hr hm ht
  refine chart_a f hz ha (lineB f ht) ?_
  intro E _ j
  have dt : Diff j f.U (-1) := odd_DU j f hz hv Nat.prime_three h2 (three_val hv) hb hc hr hm
  have da : Diff j f.a (-1) :=
    ((d1 j).down (by norm_num)).sub dt (one v).ge ht (by norm_num)
  obtain ⟨hg,lg⟩ := three_gap j f hv
  have dg : Diff j (f.ζ-f.ζ^2) (-(1/2)) := (lg.diff hg.ge).down (by norm_num)
  have dz : Diff j (f.ζ^2) (-(1/2)) := by
    have e : f.ζ^2=(-1-(f.ζ-f.ζ^2))/2 := by
      rw [eq_div_iff h2.ne];linear_combination f.hz
    have d2 : Diff j 2 0 := by simpa using ndiff j hv 2
    have dn : Diff j (-1) 0 := dneg (d1 j) (one v).ge le_rfl
    have h₀ : Ge v (f.ζ-f.ζ^2) 0 := hg.ge.down (by norm_num)
    rw [e]
    exact ddiv (((dn.down (by norm_num)).sub dg (neg1 v).ge h₀ (by norm_num)))
      (d2.down (by norm_num)) ((neg1 v).ge.sub h₀) h2 (by norm_num)
  have hq : Eqv v ((f.ζ-f.ζ^2)/f.a) (1/2) := by simpa using hg.div ha
  have lq : Log j ((f.ζ-f.ζ^2)/f.a) (-1) :=
    lg.div ((da.log ha).down (by norm_num)) hg.ne ha.ne (by norm_num)
  have dq : Diff j ((f.ζ-f.ζ^2)/f.a) (-(1/2)) := (lq.diff hq.ge).down (by norm_num)
  have e : f.b/f.a=f.ζ^2+(f.ζ-f.ζ^2)/f.a := by
    rw [div_eq_iff ha.ne,add_mul,div_mul_cancel₀ _ ha.ne]
    unfold Frame.b Frame.a
    ring
  have hζ : Eqv v f.ζ 0 := val_zeta v f.hz
  rw [e]
  exact dadd dz dq (by simpa using (hζ.pow 2).ge) (hq.ge.down (by norm_num)) (by norm_num)

theorem three (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v 3) : Chart f v (1/2) := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  obtain ⟨hb,hc,hr⟩ := units hp he f hv (Sums.six_orders hp he).2
  rcases odd_side f (odd_two hv (by decide)) hr with h|h
  · exact three_side f hz hv hb hc hr h
  · obtain ⟨hb',hc',hr'⟩ := units hp he f.flip hv (Sums.six_orders hp he).2
    exact chart_flip f (three_side f.flip hz hv hb' hc' hr' h)

theorem good_idle_side (f : Frame K x z) (hz : 0<z) (hv : At v q)
    (hq : Nat.Prime q) (h2 : q≠2) (h3 : q≠3)
    (hb : Eqv v (B x z f.ι) 0) (hc : Eqv v (C x z f.ι) 0) (hr : Eqv v f.r 0)
    (hm : Eqv v (1-f.r) 0) : Chart f v 0 := by
  have h₂ := odd_two hv h2
  have h₃ : Eqv v ((3:ℕ):K) 0 := by simpa [Eqv] using unit_three hv h3
  have ht : Ge v f.U 0 := (odd_U f hz hv h₂ hc hm).ge.down (by positivity)
  exact chart_unit f hz hv h3 le_rfl ht (fun j => odd_DU j f hz hv hq h₂ h₃ hb hc hr hm)

theorem good_idle (hp : Primitive (x^2) (y^5) (z^6)) (he : x^2+z^6=y^5)
    (f : Frame K x z) (hv : At v q) (hq : Nat.Prime q) (h2 : q≠2) (h3 : q≠3)
    (h : ord v (B x z f.ι)=0 ∧ ord v (C x z f.ι)=0) : Chart f v 0 := by
  have hz := (Sums.bases (by decide) hp.1 hp.2.2.1).2
  have hd : ¬q∣y^5 := by
    intro e
    have hpos : (0:ℝ)<((y^5).factorization q:ℝ) := by
      exact_mod_cast hq.factorization_pos_of_dvd hp.2.1.ne' e
    linarith only [h.1,h.2,hpos,sum_orders hp he f.hi hv]
  obtain ⟨hb,hc,hr⟩ := units hp he f hv hd
  rcases odd_side f (odd_two hv h2) hr with hu|hu
  · exact good_idle_side f hz hv hq h2 h3 hb hc hr hu
  · obtain ⟨hb',hc',hr'⟩ := units hp he f.flip hv hd
    exact chart_flip f (good_idle_side f.flip hz hv hq h2 h3 hb' hc' hr' hu)

end Jets
end FC.Fibre.Gauss
#print axioms FC.Fibre.Gauss.Jets.three
#print axioms FC.Fibre.Gauss.Jets.good_idle
