import ATGLocalShifted

/-! Zero shift, two lower and two upper layers. When the first
coefficient D has valuation below -1/q, a bracket for its inverse
provides a factor of [q] even after division by ξ. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.Local.Chart
open Jet FC.Positive
variable {A E : Type} [CommRing A] [Field E] {q : ℕ} {v : Val E}
    {p : Period A q v} {r : Chart p} {a b c d : A} {M : Pattern}
    {t : Template q}

theorem Common.negative (h : r.Common 1 a b d) (hq : Nat.Prime q)
    (hv : Eqv v (q:E) 1) (hδ : v r.D < ↑((-1:ℝ)/q)) :
    ∃ z w : A, p.br z ∧ p.θ z=r.D⁻¹ ∧ p.π ∣ p.F z ∧ b= -z*d+p.ξ*w := by
  have hn : r.D≠0 := by intro he; rw [he,v.map_zero] at hδ;exact not_top_lt hδ
  obtain ⟨δ,hd⟩ := Jet.finite v hn
  rw [show v r.D=↑δ from hd,WithTop.coe_lt_coe] at hδ
  have hp : 0<(q:ℝ) := by exact_mod_cast hq.pos
  have hl := (lt_div_iff₀ hp).mp hδ
  have hneg := hδ.trans (div_neg_of_neg_of_pos (by norm_num) hp)
  obtain ⟨z,hz,he⟩ := p.lift _ (hd.inv.ge.down (by linarith only [hneg]))
  have hπ : p.π ∣ p.F z := by
    rw [p.frob hz]
    apply p.divide p.brπ (p.br_pow hz q)
    rw [p.eval_pi,map_pow,he,show v (q:E)=↑(1:ℝ) from hv,
      show v ((r.D⁻¹)^q)=↑((q:ℝ)*(-δ)) from hd.inv.pow q,WithTop.coe_le_coe]
    linarith only [hl]
  have hh := h.2
  rw [map_one,one_mul] at hh
  have hk : p.θ (b+z*d)=0 := by
    rw [map_add,map_mul,he]
    field_simp
    linear_combination hh
  obtain ⟨w,hw⟩ := (p.ker _).mp hk
  exact ⟨z,w,hz,he,hπ,by linear_combination hw⟩

theorem Common.refined [IsDomain A] (h : r.Common 1 a b d) (hq : Nat.Prime q)
    (hv : Eqv v (q:E) 1) (hc : r.row 1 a b=p.ξ*c)
    (hδ : v r.D < ↑((-1:ℝ)/q)) :
    ∃ U G X : E, Eqv v U 1 ∧ Ge v G 1 ∧ p.θ c=G+X ∧
      U*X=(r.Y-r.Y^q)*(r.D⁻¹)^q*p.θ (p.fr 1 d) := by
  obtain ⟨z,w,hz,he,hπ,hb⟩ := h.negative hq hv hδ
  let Δ := r.s-p.F r.s
  let W := p.F d+Δ*p.F w
  have hm : p.ξ*c=p.F p.ξ*W-Δ*p.F z*p.F d := by
    rw [← hc,h.row 1,map_one,one_mul,p.fr_one,p.fr_one,p.fr_one,p.fr_one,hb,
      map_add,map_mul,map_neg,map_mul]
    unfold W Δ
    ring
  have hs : p.π ∣ p.ξ*(c-W) := by
    rw [mul_sub,hm,show p.F p.ξ*W-Δ*p.F z*p.F d-p.ξ*W =
      (p.F p.ξ-p.ξ)*W-Δ*p.F z*p.F d by ring]
    exact dvd_sub (dvd_mul_of_dvd_left (p.pi_dvd hq) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hπ _) _)
  have hne : p.θ p.π≠0 := by rw [p.eval_pi];exact hv.ne
  have hg : Ge v (p.θ (c-W)) 1 := by
    obtain ⟨t,ht⟩ := p.saturated (p.xi_ne hq hv) hne hs
    rw [ht,map_mul,p.eval_pi]
    simpa only [add_zero] using hv.ge.mul (p.integral t)
  refine ⟨p.θ (p.fr 1 p.ξ),p.θ (c-W),p.θ W,p.contact hq hv (k:=1) le_rfl,
    hg,by rw [map_sub,sub_add_cancel],?_⟩
  have hh := congrArg p.θ hm
  rw [map_mul,p.zero,zero_mul,map_sub,map_mul,map_mul,map_mul,p.frob hz,map_pow,he,
    eq_comm,sub_eq_zero] at hh
  have hD : p.θ Δ=r.Y-r.Y^q := by rw [show Δ=r.s-p.F r.s by rfl,map_sub,p.frob r.hs,map_pow];rfl
  rw [hD] at hh
  exact hh

variable [IsDomain A]

theorem Represents.last (h : r.Represents t) (hq : Nat.Prime q) (hv : Eqv v (q:E) 1)
    (hm : M∈patterns) (h₀ : M.1=2) (hn : M.2.1=2) :
    LastOutput v q r.Y r.D (t.shift M 1 1 0) := by
  have ha : arity M 0=2 := h₀
  have hb : arity M 1=2 := hn
  obtain ⟨a,b,hp,hl⟩ := h.attain hm (k:=1) (j:=1) (by decide) (by omega) (u:=0) le_rfl
  have hh := hp 0 (by decide) (by omega)
  rw [ha,p.shift0,one_mul] at hh
  simp only [layer,one_ne_zero,ite_false,p.shift0,one_mul,Rat.cast_zero,mul_zero,zero_div,
    add_zero] at hl
  obtain ⟨c,hc,hd⟩ := hl
  obtain ⟨d,hk⟩ := Chart.common (p.xi_ne hq hv) p.br1 (by simp)
    (by simpa only [Y,Ge,map_one,v.map_one,WithTop.coe_zero] using p.integral r.s)
    (one_dvd a) hh
  have ht := hk.transport hq hv (k:=1) le_rfl (by simp)
  rw [pow_one,map_one,div_one] at ht
  exact ⟨_,_,_,ht,p.integral c,hd,hk.refined hq hv hc⟩

theorem Represents.upper (h : r.Represents t) (hq : Nat.Prime q) (hv : Eqv v (q:E) 1)
    {P : Gain.Profile} (hs : Supported P) : t.upper P v r.Y r.D := by
  rintro M ⟨u,_,rfl⟩ h₀ hn
  have hm := pattern_mem hs.sorted q u
  exact ⟨h.first hq hv hm h₀ hn,fun ht => h.last hq hv hm h₀ ht⟩

end FC.Fibre.ATG.Local.Chart
#print axioms FC.Fibre.ATG.Local.Chart.Common.refined
#print axioms FC.Fibre.ATG.Local.Chart.Represents.upper
