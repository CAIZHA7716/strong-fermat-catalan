import RootData
namespace SFC3.Root
variable {a b N T h k I J R : ℤ}

structure Split (b N T h k I J R : ℤ) : Prop where
  gcd : h = (Int.gcd (P T b) (S T b) : ℤ)
  cases_h : h = 1 ∨ h = 3
  odd : ¬2 ∣ b
  primitive : IsCoprime T b
  parity : (k = 1 ∧ ¬2 ∣ T ∧ R = T ∧ ¬2 ∣ J) ∨
           (k = 4 ∧ 2 ∣ T ∧ T = 2*R ∧ ¬2 ∣ I)
  left : k*h*I = 4*P T b
  right : k*h*J = S T b
  square : T^2 = k*R^2
  difference : h*(I-J) = 3*R^2
  cop : IsCoprime I J
  product : (k*h)^3*I^2*J = 64*N
  nz : N ≠ 0 ∧ I ≠ 0 ∧ J ≠ 0 ∧ R ≠ 0 ∧ I-J ≠ 0

theorem assemble (ha : a ≠ 0) (hn : N ≠ 0) (eq : a^2+b^3 = N)
    (rt : T^3+3*b*T = 2*a) (cop : Int.gcd a b = 1)
    (hg : h = (Int.gcd (P T b) (S T b) : ℤ)) (hh : h = 1 ∨ h = 3)
    (hp : (k = 1 ∧ ¬2 ∣ T ∧ R = T ∧ ¬2 ∣ J) ∨
           (k = 4 ∧ 2 ∣ T ∧ T = 2*R ∧ ¬2 ∣ I))
    (hl : k*h*I = 4*P T b) (hr : k*h*J = S T b)
    (hs : T^2 = k*R^2) (hc : IsCoprime I J) : Split b N T h k I J R := by
  obtain ⟨he,ht,_⟩ := identities eq rt
  have hk : k ≠ 0 := by rcases hp with h|h <;> omega
  have hd : h*(I-J) = 3*R^2 := by
    apply mul_left_cancel₀ hk
    linear_combination hl - hr + ht + 3*hs
  have hprod : (k*h)^3*I^2*J = 64*N := by
    rw [show (k*h)^3*I^2*J = (k*h*I)^2*(k*h*J) by ring,hl,hr]
    linear_combination 16*he
  have ht0 : T ≠ 0 := by intro e; rw [e] at rt; omega
  have hr0 : R ≠ 0 := by
    intro e
    apply pow_ne_zero 2 ht0
    simp [hs,e]
  refine ⟨hg,hh,odd_b cop rt,cop_T cop rt,hp,hl,hr,hs,hd,hc,hprod,hn,?_,?_,hr0,?_⟩
  · intro e; rw [e] at hprod; simp at hprod; omega
  · intro e; rw [e] at hprod; simp at hprod; omega
  · intro e
    exact (mul_ne_zero (by decide : (3:ℤ) ≠ 0) (pow_ne_zero 2 hr0))
      (by rw [← hd,e,mul_zero])

theorem normalize (ha : a ≠ 0) (hn : N ≠ 0) (eq : a^2+b^3 = N)
    (cop : Int.gcd a b = 1) (rt : T^3+3*b*T = 2*a) :
    ∃ h k I J R : ℤ, Split b N T h k I J R := by
  let h : ℤ := Int.gcd (P T b) (S T b)
  have hh : h = 1 ∨ h = 3 := by
    unfold h
    exact_mod_cast gcd_cases (cop_T cop rt)
  obtain ⟨u,v,hu,hv,hc⟩ := split_gcd (x := P T b) (y := S T b) (h := h) rfl (by omega)
  have hb := odd_b cop rt
  by_cases ht : 2 ∣ T
  · obtain ⟨r,er⟩ := ht
    have ht : 2 ∣ T := ⟨r,er⟩
    have he : 4 ∣ S T b := ⟨r^2+b,by unfold S;rw [er];ring⟩
    have hv4 : 4 ∣ v := by
      rw [hv] at he
      rcases hh with e|e <;> rw [e] at he <;> omega
    obtain ⟨j,hj⟩ := hv4
    have ho : ¬2 ∣ u := by
      intro e
      have hP : 2 ∣ P T b := hu.symm ▸ dvd_mul_of_dvd_right e h
      have hT : 2 ∣ T^2 := dvd_pow ht (by decide)
      unfold P at hP
      omega
    refine ⟨h,4,u,j,r,assemble ha hn eq rt cop rfl hh
      (Or.inr ⟨rfl,ht,er,ho⟩) ?_ ?_ ?_ ?_⟩
    · rw [hu];ring
    · rw [hv,hj];ring
    · rw [er];ring
    · exact hc.of_isCoprime_of_dvd_right ⟨4,by rw [hj];ring⟩
  · have ho : ¬2 ∣ v := by
      intro e
      have hS : 2 ∣ S T b := hv.symm ▸ dvd_mul_of_dvd_right e h
      unfold S at hS
      have hT : 2 ∣ T^2 := by omega
      exact ht (even_iff_two_dvd.mp (Int.even_pow.mp (even_iff_two_dvd.mpr hT)).1)
    have hc4 : IsCoprime 4 v := by
      simpa using (show IsCoprime (2^2) v from (two_cop ho).pow_left)
    refine ⟨h,1,4*u,v,T,assemble ha hn eq rt cop rfl hh
      (Or.inl ⟨rfl,ht,rfl,ho⟩) ?_ ?_ ?_ (hc4.mul_left hc)⟩
    · rw [hu];ring
    · rw [hv];ring
    · ring

theorem from_zero {d m r : ℤ} (z : Descent a b d m r) (hm : 0 < m)
    (M : BasisMap ℤ) (hM : M.det ≠ 0) (hz : ((reduced a b m r).change M).A = 0)
    (ha : a ≠ 0) (hn : N ≠ 0) (eq : a^2+b^3 = N) (cop : Int.gcd a b = 1) :
    ∃ T h k I J R : ℤ, T^3+3*b*T = 2*a ∧ Split b N T h k I J R := by
  obtain ⟨_,T,_,ht⟩ := z.zero_root hm M hM hz
  obtain ⟨h,k,I,J,R,hz⟩ := normalize ha hn eq cop ht
  exact ⟨T,h,k,I,J,R,ht,hz⟩

end SFC3.Root
