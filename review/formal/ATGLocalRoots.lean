import ATGLocalCpComplete

/-! Integral compatible q-power roots and division of such systems.
Divisibility at index zero implies divisibility at every index,
and cancellation forces the componentwise quotients to be compatible. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Fibre.ATG.Local.Cp
open Perfection
variable {q : ℕ} [hq : Fact q.Prime]

theorem root (x : O q) {n : ℕ} (hn : 0<n) : ∃ y : O q, y^n=x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (incl q x) hn
  have h : ‖z‖≤1 := by
    by_contra! he
    have ht := one_lt_pow₀ he hn.ne'
    rw [← norm_pow,hz] at ht
    exact ht.not_ge (le_one _)
  obtain ⟨y,hy⟩ := int_of_le h
  exact ⟨y,inj (by rw [map_pow,hy,hz])⟩

theorem root_system (x : O q) :
    ∃ f : Perfection (O q) q, coeffMonoidHom (O q) q 0 f=x := by
  choose a ha using fun z : O q => root z hq.out.pos
  let f (n : ℕ) := a^[n] x
  have he (n : ℕ) : f (n+1)^q=f n := by
    unfold f
    rw [Function.iterate_succ_apply',ha]
  exact ⟨⟨f,he⟩,rfl⟩

theorem root_dvd {a b : O q} {n : ℕ} (hn : 0<n) (h : a^n ∣ b^n) : a ∣ b := by
  rw [dvd_iff,map_pow,map_pow,norm_pow,norm_pow] at h
  apply dvd_iff.mpr
  exact le_of_not_gt (fun he => (pow_lt_pow_left₀ he (norm_nonneg _) hn.ne').not_ge h)

abbrev component (n : ℕ) := coeffMonoidHom (O q) q n

theorem power (f : Perfection (O q) q) (n : ℕ) : component n f ^ (q^n) = component 0 f := by
  have h := coeffMonoidHom_pow_p_pow f 0 n
  rw [zero_add,map_pow] at h
  exact h

theorem systems_dvd {f g : Perfection (O q) q} (h : component 0 f ∣ component 0 g) :
    f ∣ g := by
  by_cases h₀ : component 0 f=0
  · have hg : component 0 g=0 := by rw [h₀,zero_dvd_iff] at h; exact h
    have he : f=g := by
      apply Perfection.extMonoid
      intro n
      exact (eq_zero_of_pow_eq_zero ((power f n).trans h₀)).trans
        (eq_zero_of_pow_eq_zero ((power g n).trans hg)).symm
    exact he ▸ dvd_rfl
  have hn (n : ℕ) : component n f≠0 := by
    intro hx
    exact h₀ (by rw [← power f n,hx,zero_pow (pow_pos hq.out.pos n).ne'])
  have dh (n : ℕ) : ∃ z, component n g=component n f*z :=
    root_dvd (pow_pos hq.out.pos n) (by rw [power,power]; exact h)
  choose z hz using dh
  have hp (n : ℕ) : z (n+1)^q=z n := by
    apply mul_left_cancel₀ (hn n)
    calc
      _ = (component (n+1) f)^q*z (n+1)^q := by rw [show (component (n+1) f)^q=
          component n f from f.2 n]
      _ = component n g := by rw [← mul_pow,← hz];exact g.2 n
      _ = _ := hz n
  exact ⟨⟨z,hp⟩,Perfection.extMonoid fun n => hz n⟩

end FC.Fibre.ATG.Local.Cp
#print axioms FC.Fibre.ATG.Local.Cp.root_system
#print axioms FC.Fibre.ATG.Local.Cp.systems_dvd
