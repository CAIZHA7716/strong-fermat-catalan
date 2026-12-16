import CampanaUniform

/-! A uniform coefficient bound for signed equations. Take the radical
of |abc| away from 2 and 3 and the least common multiple of |a|, |b|, |c|. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace FC.Campana
variable {a b c x y z i j k p d R M : ℕ}

def radical (n : ℕ) := ∏ p ∈ n.primeFactors.filter (fun q => q≠2 ∧ q≠3), p
def common (a b c : ℕ) := (a.lcm b).lcm c

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp h).1

theorem supports {n : ℕ} (hn : 0<n) : Supported (radical n) n := by
  rintro q ⟨hq,h₂,h₃,he⟩ hd
  apply he
  exact Finset.dvd_prod_of_mem (fun k : ℕ => k)
    (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,hn.ne'⟩,h₂,h₃⟩)

theorem order_compare (hd : 0<d) (ha : 0<a) (hx : 0<x) (hm : 0<M)
    (he : d ∣ a*x^i) (haM : a ∣ M) (h : ¬ p ∣ x) :
    d.factorization p ≤ M.factorization p := by
  have h₁ := Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd hd.ne'
    (by positivity)).mpr he) p
  rw [Nat.factorization_mul ha.ne' (by positivity),Nat.factorization_pow,Finsupp.add_apply,
    Finsupp.smul_apply,Nat.factorization_eq_zero_of_not_dvd h,smul_zero,add_zero] at h₁
  exact h₁.trans (Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd ha.ne' hm.ne').mpr haM) p)

theorem primitive_scale (hd : 0<d) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hg : (x.gcd y).gcd z=1)
    (h₁ : d ∣ a*x^i) (h₂ : d ∣ b*y^j) (h₃ : d ∣ c*z^k) :
    d ∣ common a b c := by
  have hm : 0 < common a b c := Nat.lcm_pos (Nat.lcm_pos ha hb) hc
  apply (Nat.factorization_le_iff_dvd hd.ne' hm.ne').mp
  apply Finsupp.le_def.mpr
  intro q
  by_cases hq : q.Prime
  · by_cases hqx : q ∣ x
    · by_cases hqy : q ∣ y
      · have hqz : ¬q ∣ z := by
          intro hh
          exact hq.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd hqx hqy) hh)
        exact order_compare hd hc hz hm h₃ (Nat.dvd_lcm_right _ _) hqz
      exact order_compare hd hb hy hm h₂
        ((Nat.dvd_lcm_right a b).trans (Nat.dvd_lcm_left _ _)) hqy
    exact order_compare hd ha hx hm h₁
      ((Nat.dvd_lcm_left a b).trans (Nat.dvd_lcm_left _ _)) hqx
  rw [(Nat.factorization_eq_zero_iff d q).mpr (Or.inl hq)]
  exact Nat.zero_le _

theorem Inputs.coefficients (s : Inputs) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hg : (x.gcd y).gcd z=1)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (hh : Hyper i j k)
    (he : AddRel (a*x^i) (b*y^j) (c*z^k)) :
    mx (a*x^i) (b*y^j) (c*z^k) < common a b c * cap (radical (a*b*c)) := by
  obtain ⟨d,u,v,w,hd,_,h₁,h₂,h₃,hp⟩ := normalize (by positivity) (by positivity)
    (by positivity) he
  have hm := primitive_scale hd ha hb hc hx hy hz hg
    (show d ∣ a*x^i from ⟨u,h₁⟩) (show d ∣ b*y^j from ⟨v,h₂⟩)
    (show d ∣ c*z^k from ⟨w,h₃⟩)
  have hs := supports (show 0<a*b*c by positivity)
  have sa := hs.of_dvd (show a ∣ a*b*c by exact (dvd_mul_right a b).trans (dvd_mul_right _ _))
  have sb := hs.of_dvd (show b ∣ a*b*c by exact (dvd_mul_left b a).trans (dvd_mul_right _ _))
  have sc := hs.of_dvd (show c ∣ a*b*c from dvd_mul_left _ _)
  have sd : Supported (radical (a*b*c)) d := by
    intro q hq hh
    have hq' : q ∣ (x.gcd y).gcd z := Nat.dvd_gcd (Nat.dvd_gcd
      (hq.1.dvd_of_dvd_pow ((hq.1.dvd_mul.mp (hh.trans (show d ∣ a*x^i from ⟨u,h₁⟩))).resolve_left (sa q hq)))
      (hq.1.dvd_of_dvd_pow ((hq.1.dvd_mul.mp (hh.trans (show d ∣ b*y^j from ⟨v,h₂⟩))).resolve_left (sb q hq))))
      (hq.1.dvd_of_dvd_pow ((hq.1.dvd_mul.mp (hh.trans (show d ∣ c*z^k from ⟨w,h₃⟩))).resolve_left (sc q hq)))
    exact hq.1.not_dvd_one (hg ▸ hq')
  have hu := ((sa.full i).mul (full_pow _ i x) ha (by positivity)).unscale hd hp.1 sd h₁
  have hv := ((sb.full j).mul (full_pow _ j y) hb (by positivity)).unscale hd hp.2.1 sd h₂
  have hw := ((sc.full k).mul (full_pow _ k z) hc (by positivity)).unscale hd hp.2.2.1 sd h₃
  have hlt := s.uniform (radical_pos _) hi hj hk hh u v w hp hu hv hw
  have hle := Nat.le_of_dvd (Nat.lcm_pos (Nat.lcm_pos ha hb) hc) hm
  rw [h₁,h₂,h₃]
  unfold mx
  rw [Nat.mul_max_mul_left,Nat.mul_max_mul_left]
  exact (Nat.mul_lt_mul_of_pos_left hlt hd).trans_le (Nat.mul_le_mul_right _ hle)

theorem Inputs.signed (s : Inputs) {a b c x y z : ℤ}
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (hg : (x.natAbs.gcd y.natAbs).gcd z.natAbs=1)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (hh : Hyper i j k)
    (he : a*x^i+b*y^j=c*z^k) :
    mx (a*x^i).natAbs (b*y^j).natAbs (c*z^k).natAbs <
      common a.natAbs b.natAbs c.natAbs * cap (radical (a*b*c).natAbs) := by
  have hr : AddRel (a*x^i).natAbs (b*y^j).natAbs (c*z^k).natAbs := by
    unfold AddRel;omega
  simp only [Int.natAbs_mul,Int.natAbs_pow] at hr ⊢
  exact s.coefficients (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hg hi hj hk hh hr

end FC.Campana
#print axioms FC.Campana.primitive_scale
#print axioms FC.Campana.Inputs.signed
