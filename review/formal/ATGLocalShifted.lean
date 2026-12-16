import ATGLocalRows

/-! On the common kernel of both lower layers the integral column
satisfies a divisibility relation. Transporting that relation by
Frobenius gives the upper reading for every k≥1, not just adjacent slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.Local.Chart
open Jet FC.Positive
variable {A E : Type} [CommRing A] [Field E] {q k : ℕ} {v : Val E}
    {p : Period A q v} {r : Chart p} {a b c d R : A} {M : Pattern}
    {t : Template q} {x : ℚ}

def Common (r : Chart p) (R a b d : A) :=
  a+r.s*b=p.ξ*(R*d) ∧ p.θ R*p.θ d+r.D*p.θ b=0

theorem common [IsDomain A] (hξ : p.ξ≠0) (hR : p.br R) (hn : p.θ R≠0)
    (hr : v (p.θ R)≤v r.Y) (ha : R ∣ a) (h : r.vanishes 0 2 a b) :
    ∃ d, r.Common R a b d := by
  obtain ⟨c,hc,hd⟩ := h.2 rfl
  change a+r.s*b=p.ξ*c at hc
  change p.θ c+r.D*p.θ b=0 at hd
  have he : R ∣ p.ξ*c := by
    rw [← hc]
    exact dvd_add ha (dvd_mul_of_dvd_left (p.divide hR r.hs hr) _)
  obtain ⟨d,rfl⟩ := p.saturated hξ hn he
  rw [map_mul] at hd
  exact ⟨d,hc,hd⟩

theorem Common.transport (h : r.Common R a b d) (hq : Nat.Prime q)
    (hv : Eqv v (q:E) 1) (hk : 1≤k) (hn : p.θ R≠0) :
    Transport v (q^k) (r.D/p.θ R) (p.θ (p.fr k d)) (p.θ (p.fr k b)) := by
  refine ⟨p.θ d,p.θ b,p.integral d,p.integral b,?_,p.congruent hq hv hk d,
    p.congruent hq hv hk b⟩
  field_simp
  linear_combination h.2

theorem Common.row (h : r.Common R a b d) (k : ℕ) :
    r.row k a b=(r.s-p.fr k r.s)*p.fr k b+p.fr k R*p.fr k p.ξ*p.fr k d := by
  have he := congrArg (p.fr k) h.1
  simp only [map_add,map_mul] at he
  unfold Chart.row
  linear_combination he

theorem Common.upper (h : r.Common R a b d) (hR : p.br R) (k : ℕ) :
    p.θ (r.row k a b)=(r.Y-r.Y^(q^k))*p.θ (p.fr k b)+
      (p.θ R)^(q^k)*p.θ (p.fr k p.ξ)*p.θ (p.fr k d) := by
  rw [h.row k]
  simp only [map_add,map_sub,map_mul,p.mapped hR,p.mapped r.hs,Y]

theorem Represents.common [IsDomain A] (h : r.Represents t)
    (hq : Nat.Prime q) (hv : Eqv v (q:E) 1) (hm : M∈patterns)
    (h₀ : M.1=2) (hk : 1≤k) (hk' : k≤2) (hn : 0<arity M k) (hx : 0≤x)
    (hy : Ge v r.Y (x:ℝ)) :
    ∃ a b d, r.Common (p.shift x) a b d ∧
      Eqv v (p.θ (r.row k a b)) (t.shift M k 0 x+(q:ℝ)^k*x/2) := by
  obtain ⟨a,b,hp,hl⟩ := h.attain hm hk' hn hx
  have ha : arity M 0=2 := h₀
  have hh := hp 0 hk (by omega)
  rw [ha] at hh
  obtain ⟨d,hd⟩ := Chart.common (p.xi_ne hq hv) (p.brShift _ hx) (p.order x hx).ne
    ((show v (p.θ (p.shift x))=↑(x:ℝ) from p.order x hx).le.trans hy)
    (dvd_mul_right _ _) hh
  exact ⟨_,b,d,hd,hl⟩

theorem Represents.shifted [IsDomain A] (h : r.Represents t)
    (hq : Nat.Prime q) (hv : Eqv v (q:E) 1) {P : Gain.Profile} (hs : Supported P) :
    t.shifted P v r.Y r.D := by
  rintro M ⟨u,_,rfl⟩ h₀ k hk hk' hn x hx hy
  obtain ⟨a,b,d,hc,hl⟩ := h.common hq hv (pattern_mem hs.sorted _ _) h₀ hk hk'
    (by rw [hn];decide) hx hy
  rw [hc.upper (p.brShift _ hx)] at hl
  exact ⟨p.θ (p.shift x),p.θ (p.fr k p.ξ),p.θ (p.fr k d),p.θ (p.fr k b),p.order x hx,
    p.contact hq hv hk,hc.transport hq hv hk (p.order _ hx).ne,
    by simpa only [Nat.cast_pow] using hl⟩

theorem Represents.first [IsDomain A] (h : r.Represents t)
    (hq : Nat.Prime q) (hv : Eqv v (q:E) 1) (hm : M∈patterns)
    (h₀ : M.1=2) (hn : 0<M.2.1) :
    FirstOutput v q r.Y r.D (t.shift M 1 0 0) := by
  obtain ⟨a,b,d,hc,hl⟩ := h.common hq hv hm h₀ (k:=1) le_rfl (by decide)
    hn (x:=0) le_rfl (by simpa only [Rat.cast_zero,Y] using p.integral r.s)
  rw [p.shift0] at hc
  have ht := hc.transport hq hv (k:=1) le_rfl (by simp)
  rw [hc.upper p.br1] at hl
  simp only [pow_one,map_one,div_one,one_pow,one_mul,Rat.cast_zero,mul_zero,zero_div,add_zero] at ht hl
  exact ⟨_,_,_,ht,p.contact hq hv (k:=1) le_rfl,hl⟩

end FC.Fibre.ATG.Local.Chart
#print axioms FC.Fibre.ATG.Local.Chart.Represents.shifted
#print axioms FC.Fibre.ATG.Local.Chart.Represents.first
