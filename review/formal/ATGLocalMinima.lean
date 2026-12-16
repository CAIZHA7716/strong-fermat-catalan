import ATGLocalInputs

/-! The lexicographic order allows a short witness for a nonzero
reading. The first coordinate is the shifted generator times the
squared divisors of every earlier slot. The second layer requires
one additional factor at the current slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.Local.Chart
open Jet FC.Positive
variable {A E : Type} [CommRing A] [Field E] {q : ℕ} {v : Val E}
    {p : Period A q v} (r : Chart p) (M : Pattern) (k j : ℕ) (u w : ℚ)

theorem prior_guard (hf : Function.Bijective p.F) (s t : A) :
    r.prior M k (s*p.guard hf k*t) 0 := by
  intro i hi _
  obtain ⟨c,hc⟩ := p.guard_dvd hf hi
  have he : r.row i (s*p.guard hf k*t) 0 =
      p.ξ*(p.ξ*(p.fr i s*c*p.fr i t)) := by
    rw [row,map_zero,mul_zero,add_zero,map_mul,map_mul,hc]
    ring
  exact ⟨by rw [he,map_mul,p.zero,zero_mul],fun _ =>
    ⟨_,he,by simp only [linear,map_mul,p.zero,map_zero,mul_zero,zero_mul,zero_add]⟩⟩

variable [IsDomain A]

theorem witness (hq : q.Prime) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F) :
    ∃ z∈r.inputs M k j u w, r.output k j z≠0 := by
  let s := p.shift (u-min u w)
  let a := s*p.guard hf k
  have ht : 0≤u-min u w := sub_nonneg.mpr (min_le_left _ _)
  have ha : p.θ (p.fr k a)≠0 := by
    unfold a s
    rw [map_mul,map_mul,p.mapped (p.brShift _ ht)]
    exact mul_ne_zero (pow_ne_zero _ (p.order _ ht).ne) (p.guard_ne hf hq hv k)
  by_cases hj : j=0
  · refine ⟨(a,0),⟨dvd_mul_right _ _,dvd_zero _,?_,fun h => (h hj).elim⟩,?_⟩
    · simpa only [mul_one,a] using r.prior_guard M k hf s 1
    simpa only [output,hj,ite_true,row,map_zero,mul_zero,add_zero] using ha
  let t := p.divisor hf k
  have he : r.row k (a*t) 0=p.ξ*p.fr k a := by
    unfold t
    rw [row,map_zero,mul_zero,add_zero,map_mul,p.image_divisor,mul_comm]
  refine ⟨(a*t,0),⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,dvd_zero _,
    r.prior_guard M k hf s t,fun _ => ?_⟩,?_⟩
  · change p.θ (r.row k (a*t) 0)=0
    rw [he,map_mul,p.zero,zero_mul]
  simpa only [output,hj,ite_false,he,p.coeff_mul (p.xi_ne hq hv),linear,map_zero,mul_zero,
    add_zero] using ha

theorem range_eq (hξ : p.ξ≠0) :
    r.values M k j u w =
      {m : ℝ | ∃ z∈r.inputs M k j u w,
        Eqv v (r.output k j z) (m-(q:ℝ)^k*(min u w:ℚ))} := by
  ext m
  constructor
  · rintro ⟨a,b,ha,hb,hp,hl⟩
    by_cases hj : j=0
    · exact ⟨(a,b),⟨ha,hb,hp,fun h => (h hj).elim⟩,by
        simpa only [layer,output,hj,ite_true] using hl⟩
    simp only [layer,hj,ite_false] at hl
    obtain ⟨c,hc,he⟩ := hl
    exact ⟨(a,b),⟨ha,hb,hp,fun _ => by
      change p.θ (r.row k a b)=0
      rw [hc,map_mul,p.zero,zero_mul]⟩,
      by simpa only [output,hj,ite_false,hc,p.coeff_mul hξ] using he⟩
  rintro ⟨⟨a,b⟩,⟨ha,hb,hp,h0⟩,he⟩
  refine ⟨a,b,ha,hb,hp,?_⟩
  by_cases hj : j=0
  · simpa only [layer,output,hj,ite_true] using he
  rw [layer,ite_eq_right hj]
  exact ⟨_,p.coeff_eq hξ (h0 hj),by simpa only [output,hj,ite_false] using he⟩

theorem minima (hq : q.Prime) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F) :
    r.Minima := by
  intro M _ k _ j _ u w
  have hξ := p.xi_ne hq hv
  rw [range_eq r M k j u w hξ]
  exact (r.generated M k j u w hξ hf).least (r.reads M k j u w hξ hf)
    (r.witness M k j u w hq hv hf) _

theorem exists_template (hq : q.Prime) (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F) :
    ∃ t : Template q, r.Represents t :=
  r.template (r.minima hq hv hf)

end FC.Fibre.ATG.Local.Chart
#print axioms FC.Fibre.ATG.Local.Chart.witness
#print axioms FC.Fibre.ATG.Local.Chart.minima
#print axioms FC.Fibre.ATG.Local.Chart.exists_template
