import OcticJetOrder

/-! Differential bounds on the unit and nonunit sides. The argument
for a nonunit T only differentiates 1+T⁴ as a sum of integral terms. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Fibre.Octic
open Jet

variable {K E : Type} [Field K] [Field E] {v : Val K} {x z B q : ℕ} {a d : ℝ} {u : K}

theorem log_neg (j : Lift v E) : Log j (-1) 0 := by
  simpa using ((diff_one j).neg (val_one v).ge le_rfl).log (val_one v).neg

theorem log_of_sq (hv : Place v q) (j : Lift v E) (hu : u≠0)
    (hs : Log j (u^2) a) (ha : a≤0) : Log j u (a-e q) :=
  hs.root hu hv.twoCast ha

theorem diff_of_sq (hv : Place v q) (j : Lift v E) (hu : Eqv v u 0)
    (hs : Diff j (u^2) a) (ha : a≤0) : Diff j u (a-e q) := by
  have ls : Log j (u^2) a := by simpa using hs.log (hu.pow 2)
  simpa using (log_of_sq hv j hu.ne ls ha).diff hu.ge

theorem improve_sq (j : Lift v E) {w k : K} {d : ℝ}
    (hw : Eqv v w d) (hd : 0<d) (hk : k≠0) (lk : Log j k (-1))
    (he : w^2+1=k*w) : Log j w (-1) := by
  apply Log.improve
  intro b hb lb
  let t := min (-1) (2*d+b)
  have ht : t≤-1 := min_le_left _ _
  have ht₀ : t≤0 := by linarith
  have ht' : t≤2*d+b := min_le_right _ _
  have h2 : Eqv v (w^2) (2*d) := by simpa using hw.pow 2
  have h1 : Eqv v (w^2+1) 0 := by
    rw [add_comm];exact (val_one v).add_ge h2.ge (by positivity)
  have d2 : Diff j (w^2) t := ((lb.repeat_pow hw.ne (by linarith) 2).diff h2.ge).down ht'
  have d1 := d2.add ((diff_one j).down ht₀) (h2.ge.down (by positivity)) (val_one v).ge ht₀
  have l1 : Log j (w^2+1) t := by simpa using d1.log h1
  rw [he] at l1
  exact ⟨t,lt_min hb (by linarith),l1.cancel (lk.down ht) hk hw.ne ht₀⟩

namespace Root

variable [CharZero K] (r : Root K B z)

theorem s_form (h : Input x z B) : ∃ i : K, i^2= -1 ∧ r.s=i*(x:K)/(z:K)^2 := by
  have hn : (x:K)≠0 := by exact_mod_cast h.hx.ne'
  have hn' : (z:K)≠0 := by exact_mod_cast h.hz.ne'
  refine ⟨r.s*z^2/x,?_,?_⟩
  · rw [div_pow,mul_pow,r.s2 h]
    field_simp
  · field_simp

theorem ls (h : Input x z B) (hv : Place v q) (hq : q.Prime) (j : Lift v E) :
    Log j r.s (-1) := by
  obtain ⟨i,hi,eq⟩ := r.s_form h
  have hx := hv.nlog hq j x h.hx
  have hz := (hv.nlog hq j z h.hz).repeat_pow (hv _ h.hz).ne (by norm_num) 2
  have hx' := (hv _ h.hx).ne
  have hi' := (val_i v hi).ne
  have li : Log j i (-1) := (i_log hv j hi).down (by linarith only [e_le q])
  rw [eq]
  exact (li.mul hx hi' hx' (by norm_num)).div hz (mul_ne_zero hi' hx')
    (pow_ne_zero _ (hv _ h.hz).ne) (by norm_num)

theorem lt_bound (h : Input x z B) (hv : Place v q) (hq : q.Prime) (j : Lift v E) :
    Log j r.t (-1-e q) := by
  apply log_of_sq hv j (r.vt h hv).ne _ (by norm_num)
  have hb := hv.nlog hq j B h.hb
  have hz := (hv.nlog hq j z h.hz).repeat_pow (hv _ h.hz).ne (by norm_num) 4
  rw [r.t2 h.hz,←neg_one_mul]
  exact (((log_neg j).down (by norm_num)).mul hb (neg_ne_zero.mpr one_ne_zero)
    (hv _ h.hb).ne (by norm_num)).div hz
    (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (hv _ h.hb).ne)
    (hv.z4 h.hz).ne (by norm_num)

theorem ds (h : Input x z B) (hv : Place v q) (j : Lift v E)
    (hc : m q (z^4)=0) : Diff j r.s (-e q) := by
  obtain ⟨i,hi,eq⟩ := r.s_form h
  have ht : -e q≤0 := by linarith only [e_nonneg q]
  have hv2 : Eqv v ((z:K)^2) 0 := by
    have h4 := hv.z4 h.hz
    rw [hc,show 4=2*2 by decide,pow_mul] at h4
    simpa using h4.root (by decide)
  have hi' := val_i v hi
  have di : Diff j i (-e q) := by simpa using (i_log hv j hi).diff hi'.ge
  obtain ⟨dx,hx⟩ := diff_nat j x
  obtain ⟨dz,hz⟩ := diff_nat j z
  rw [eq]
  exact (di.mul (dx.down ht) hi'.ge hx ht).unitDiv ((dz.pow hz le_rfl 2).down ht)
    (by simpa using hi'.ge.mul hx) hv2 ht

theorem dt (h : Input x z B) (hv : Place v q) (hq : q.Prime) (j : Lift v E)
    (hc : m q (z^4)=0) (hb : m q B=0 ∨ 2≤m q B) : Diff j r.t (-e q) := by
  have ht := r.vt h hv
  rcases hb with hb|hb
  · rw [hb,hc,sub_zero,zero_div] at ht
    have h4 := hv.z4 h.hz
    rw [hc] at h4
    obtain ⟨db,hb'⟩ := diff_nat j B
    obtain ⟨dz,hz⟩ := diff_nat j z
    have d2 : Diff j (r.t^2) 0 := by
      rw [r.t2 h.hz]
      exact (db.neg hb' le_rfl).unitDiv (dz.pow hz le_rfl 4) hb'.neg h4 le_rfl
    simpa using diff_of_sq hv j ht d2 le_rfl
  · exact ((r.lt_bound h hv hq j).diff ht.ge).down (by linarith only [hc,hb])

theorem du_unit (h : Input x z B) (hv : Place v q) (hq : q.Prime) (j : Lift v E)
    (hc : m q (z^4)=0) (hb : m q B=0 ∨ 2≤m q B) : Diff j r.U (-(2*e q)) := by
  have hu := r.vu_unit h hv hq hc
  have hd : -e q≤0 := by linarith only [e_nonneg q]
  have d2 : Diff j (r.U^2) (-e q) := by
    rw [r.u_eq h.hz]
    exact (r.ds h hv j hc).add (r.dt h hv hq j hc hb)
      ((r.vs h hv).ge.down (by linarith only [hc,m_nonneg q x]))
      ((r.vt h hv).ge.down (by linarith only [hc,m_nonneg q B])) hd
  exact (diff_of_sq hv j hu d2 hd).down (by linarith)

theorem du_pos (h : Input x z B) (hv : Place v q) (hq : q.Prime) (j : Lift v E)
    (hu : Eqv v r.U d) (hd : 0<d) : Diff j r.U (d-1-e q) := by
  have h2 := (diff_two j).log hv.two
  have h2' : Log j 2 (-1) := h2.down (by linarith only [e_le q])
  have ls := h2'.mul (r.ls h hv hq j) hv.two.ne (r.vs h hv).ne (by norm_num)
  have eq : (r.U^2)^2+1=2*r.s*r.U^2 := by rw [←pow_mul];exact r.s_eq h.hz
  have lu := improve_sq j (hu.pow 2) (by positivity) (mul_ne_zero hv.two.ne (r.vs h hv).ne) ls eq
  exact ((log_of_sq hv j hu.ne lu (by norm_num)).diff hu.ge).down (by linarith)

end Root
end FC.Fibre.Octic
#print axioms FC.Fibre.Octic.Root.du_unit
#print axioms FC.Fibre.Octic.Root.du_pos
