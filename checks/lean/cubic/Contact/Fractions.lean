import Projective

namespace SFC3.Contact
open Polynomial

variable {A K k : Type*} [CommRing A] [Field K] [Field k]
  {ι : A →+* K} {π : A →+* k} {f g : Plane A} {W : K[X]} {m : ℕ}

noncomputable def over (ι : A →+* K) (f : Plane A) := f.map (mapRingHom ι)

theorem slope_over (ι : A →+* K) (f : Plane A) : slope (over ι f) = ι (slope f) := by
  rw [over,slope,coeff_map]
  exact coeff_map ι _

theorem graph_over (ι : A →+* K) (g : Plane A) (V : A[X]) (n : ℕ) :
    ((over ι g).eval (V.map ι)).coeff n = ι ((g.eval V).coeff n) := by
  change ((g.map (mapRingHom ι)).eval (mapRingHom ι V)).coeff n = _
  rw [eval_map,eval₂_at_apply]
  exact coeff_map ι _

theorem extend_over (ι : A →+* K) (V : A[X]) (c : A) (n : ℕ) :
    (extend V n c).map ι = extend (V.map ι) n (ι c) := by
  simp [extend]

theorem update_div {h : Plane K} {z : K} (hd : slope h ≠ 0) :
    Update h W m z ↔ z = -((h.eval W).coeff m) / slope h := by
  rw [Update,eq_div_iff hd]

/-- A rational trace lifts coefficient by coefficient if the only divisor is a unit. -/
theorem descend_steps (inj : Function.Injective ι) (hu : IsUnit (slope f))
    (h : Steps (over ι f) (over ι g) m W) :
    ∃ V : A[X], Steps f g m V ∧ V.map ι = W := by
  induction h with
  | start hf =>
    refine ⟨0,Steps.start (inj ?_),by simp⟩
    rw [point_origin,over,coeff_map] at hf
    rw [point_origin,map_zero ι]
    exact (coeff_map (p := f.coeff 0) ι 0).symm.trans hf
  | @step n W c prev skip next ih =>
    obtain ⟨V,hV,rfl⟩ := ih
    rw [graph_over] at skip
    have hv : (g.eval V).coeff n = 0 := inj (skip.trans (map_zero ι).symm)
    obtain ⟨a,ha,_⟩ := update_unique hu V (n+1)
    have hd : ι (slope f) ≠ 0 := (hu.map ι).ne_zero
    have he : ι a = c := by
      apply mul_right_cancel₀ hd
      rw [← map_mul,show a*slope f = _ from ha,map_neg]
      rw [Update,slope_over,graph_over] at next
      exact next.symm
    exact ⟨_,Steps.step hV hv ha,by rw [extend_over,he]⟩

variable [IsLocalHom π] {u v : A}

/-- A checked fraction c = u/v with nonzero residue numerator gives the last
    coefficient. The equality after clearing v suffices for this direction. -/
theorem fraction_certificate (inj : Function.Injective ι) (hd : π (slope f) ≠ 0)
    (steps : Steps (over ι f) (over ι g) m W) (hm : 0 < m)
    (ratio : ((over ι g).eval W).coeff m * ι v = ι u) (hu : π u ≠ 0) :
    ∃ V, Certificate π f g V m ∧ V.map ι = W := by
  obtain ⟨V,hs,rfl⟩ := descend_steps inj (IsUnit.of_map π _ hd.isUnit) steps
  rw [graph_over,← map_mul] at ratio
  refine ⟨V,hs.certify hm hd ?_,rfl⟩
  intro h
  exact hu (by rw [← inj ratio,map_mul,h,zero_mul])

/-- End-to-end conditional statement. K can be the rational field and A its
    subring of fractions with denominator prime to p. -/
theorem fraction_section [IsDomain A] {F G : A → A → A → A} {d e : ℕ}
    {i j l x y z : A} {a b c : k}
    (inj : Function.Injective ι) (hd : π (slope f) ≠ 0)
    (steps : Steps (over ι f) (over ι g) m W) (hm : 0 < m)
    (ratio : ((over ι g).eval W).coeff m * ι v = ι u) (hu : π u ≠ 0)
    (hF : Chart F f i j l d) (hG : Chart G g i j l e) (hi : π i ≠ 0)
    (hv : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (ho : π i*b = π j*a) (ho' : π i*c = π l*a)
    (hn : π x ≠ 0 ∨ π y ≠ 0 ∨ π z ≠ 0)
    (hy : π x*b = π y*a) (hz : π x*c = π z*a)
    (ef : F x y z = 0) (eg : G x y z = 0) :
    ∃ r : K, r ≠ 0 ∧ r*ι x = ι i ∧ r*ι y = ι j ∧ r*ι z = ι l := by
  obtain ⟨V,cert,_⟩ := fraction_certificate inj hd steps hm ratio hu
  have ha := nonzero_pivot hi hv ho ho'
  obtain ⟨r,rx,ry,rz⟩ := projective_unique cert hF hG hi hn
    (through_residue ha ho hy) (through_residue ha ho' hz) ef eg
  exact ⟨ι r,(r.isUnit.map ι).ne_zero,by rw [← map_mul,rx],
    by rw [← map_mul,ry],by rw [← map_mul,rz]⟩

end SFC3.Contact
