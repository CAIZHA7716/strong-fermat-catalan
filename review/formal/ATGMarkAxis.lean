import ATGMarkBound

/-! For the rational test [0:1] use flags α=(1,0) and β=(-1,1).
Then y=1 is a valid finite chart and its row is exactly a+b.
Every allowed column is divisible by the full earlier block, which
makes the single-column bound an equality at every layer. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet FC.Positive
variable {A E : Type} [CommRing A] [IsDomain A] [Field E]
  {q k j : ℕ} {v : Val E} {p : Period A q v} {M : Pattern} {a b : A}

def axisChart (p : Period A q v) : Chart p := ⟨1,p.br1,0⟩

theorem Period.remove (hξ : p.ξ≠0) (ha : p.θ a≠0) {n : ℕ}
    (h : p.ξ^n ∣ a*b) : p.ξ^n ∣ b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have he : p.ξ∣a*b := dvd_trans (dvd_pow_self _ (by omega)) h
    have hh := (p.ker _).mpr he
    rw [map_mul] at hh
    obtain ⟨d,hd⟩ := (p.ker b).mp ((mul_eq_zero.mp hh).resolve_left ha)
    rw [hd,pow_succ']
    apply mul_dvd_mul_left
    apply ih
    rw [hd,pow_succ',mul_left_comm a p.ξ] at h
    exact (mul_dvd_mul_iff_left hξ).mp h

omit [IsDomain A] in
theorem axis_vanishes (h : (axisChart p).vanishes k (arity M k) a b)
    (hm : M∈patterns) :
    p.ξ^arity M k ∣ p.fr k (a+b) := by
  have hu : arity M k≤2 := by
    rcases M with ⟨i,j,n⟩
    simp [patterns] at hm
    unfold arity
    split_ifs <;> dsimp <;> omega
  have he : (axisChart p).row k a b=p.fr k (a+b) := by simp [Chart.row,axisChart]
  rcases (show arity M k=0 ∨ arity M k=1 ∨ arity M k=2 by omega) with ht|ht|ht
  · simp [ht]
  · rw [ht,pow_one,←he]
    exact (p.ker _).mp h.1
  obtain ⟨c,hc,hd⟩ := h.2 ht
  have hh : p.θ c=0 := by simpa only [Chart.linear,axisChart,zero_mul,add_zero] using hd
  rw [ht,pow_two,←he,hc]
  exact mul_dvd_mul_left _ ((p.ker _).mp hh)

theorem axis_prior (hq : q.Prime) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F)
    (hm : M∈patterns) (h : (axisChart p).prior M k a b) :
    p.block hf M k ∣ a+b := by
  induction k with
  | zero => simp [Period.block]
  | succ k ih =>
    obtain ⟨hp,hn⟩ := ((axisChart p).prior_succ M k a b).mp h
    obtain ⟨d,hd⟩ := ih hp
    have hx : p.ξ^arity M k ∣ p.fr k (a+b) := by
      by_cases hk : arity M k=0
      · simp [hk]
      exact axis_vanishes (hn (Nat.pos_of_ne_zero hk)) hm
    rw [hd,map_mul] at hx
    have hy := Period.remove (p.xi_ne hq hv) (p.block_value hf M hq hv k).ne hx
    have he : p.divisor hf k ^ arity M k ∣ d := by
      obtain ⟨w,hw⟩ := hy
      obtain ⟨s,hs⟩ := (p.fr_bijective hf k).surjective w
      exact ⟨s,(p.fr_bijective hf k).injective (by rw [hw,map_mul,map_pow,p.image_divisor,hs])⟩
    rw [hd,show p.block hf M (k+1)=p.block hf M k*p.divisor hf k^arity M k by
      rw [Period.block,Period.block,Finset.prod_range_succ]]
    exact mul_dvd_mul_left _ he

theorem axis_layer (hq : q.Prime) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F)
    (hm : M∈patterns) (hp : (axisChart p).prior M k a b) {m : ℝ}
    (hl : (axisChart p).layer k j a b m) : count M k ≤ m := by
  have he : (axisChart p).row k a b=p.fr k (a+b) := by simp [Chart.row,axisChart]
  have hd := map_dvd (p.fr k) (axis_prior hq hv hf hm hp)
  have hb := p.block_value hf M hq hv k
  have ge {c : A} (hc : p.fr k (p.block hf M k) ∣ c) (hz : Eqv v (p.θ c) m) :
      count M k ≤ m := by
    obtain ⟨s,rfl⟩ := hc
    rw [map_mul] at hz
    have hh := hb.ge.mul (p.integral s)
    rw [add_zero] at hh
    exact WithTop.coe_le_coe.mp (hh.trans_eq hz)
  rw [Chart.layer] at hl
  split at hl
  · rw [he] at hl
    exact ge hd hl
  obtain ⟨c,hc,hm⟩ := hl
  rw [←he,hc] at hd
  have hc' := p.saturated (p.xi_ne hq hv) hb.ne hd
  exact ge hc' (by simpa only [Chart.linear,axisChart,zero_mul,add_zero] using hm)

theorem axis_shift (hq : q.Prime) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F)
    {t : Template q} (h : (axisChart p).Represents t) (hm : M∈patterns)
    (hk : k≤2) (hj : j<arity M k) (x : ℚ) (hx : 0≤x) :
    t.shift M k j x = count M k - (q:ℝ)^k*x/2 := by
  have hc : Eqv v (axisChart p).Y 0 := by
    rw [Chart.Y,axisChart,map_one]
    exact val_one _
  have h₀ := h.other_bound hq hv hf hm hk hj x hx hc
  obtain ⟨a,b,hp,hl⟩ := h.attain hm hk hj hx
  linarith only [h₀,axis_layer hq hv hf hm hp hl]

variable {K : Type} [Field K] [NumberField K] {l : ℕ} {t : Template q}

theorem PlaceRing.actual.axis {b : PlaceRing K q l} {hq : q.Prime}
    (h : b.actual hq 1 t) : (axisChart b.p).Represents t := by
  let T := b.firstOrder hq
  have he : T.algebraic b.φ 1=T.ι (axisChart b.p).s+T.eps (axisChart b.p).D := by
    simp only [map_one,axisChart,T.eps_zero,add_zero]
  obtain ⟨s,hs⟩ := (axisChart b.p).exists_template hq (b.normalized hq) b.bij
  have ht := Thick.slot_least (b.normalized hq) b.bij he hs
  intro M hm k hk j hj u w
  rw [(h M hm k hk j hj u w).unique (ht M hm k hk j hj u w)]
  exact hs M hm k hk j hj u w

end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.axis_shift
#print axioms FC.Fibre.ATG.Local.PlaceRing.actual.axis
