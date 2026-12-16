import Dual24LocalPole
import FlagJet

/-! The shift T ↦ (T−1)/(T+1) maps small T to a long cubic flag
and large T to a short flag. Keep the order of W = T² in each conclusion. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace FC.Dual24Local
open Jet
variable {K E : Type} [Field K] [Field E] [CharZero K]
    {v : Val K} {j : Lift v E} {T U Y κ z : K} {l : Bool} {a b d k m : ℝ}

omit [CharZero K] in
theorem perturb (hk : 1≤k) (hy : Eqv v Y d) (hd : 0<d) (hl : Log j Y (-k))
    (hc : Eqv v κ a) (hκ : Log j κ (-1)) (he : U^3-eps l=κ*Y/(1+Y)) :
    Eqv v (U^3-eps l) (a+d) ∧ Log j (U^3-eps l) (-k) := by
  have hs := (val_one v).add_ge hy.ge hd
  have ht := ((diff_one j).down (show -k≤0 by linarith)).add
    ((hl.diff hy.ge).down (by linarith)) (val_one v).ge (hy.ge.down hd.le) (by linarith)
  have h₁ : Log j (1+Y) (-k) := by simpa only [sub_zero] using ht.log hs
  rw [he]
  exact ⟨((hc.mul hy).div hs).shift (by ring),
    ((hκ.down (by linarith)).mul hl hc.ne hy.ne (by linarith)).div h₁
      (mul_ne_zero hc.ne hy.ne) hs.ne (by linarith)⟩

theorem pole_shift {u : ℚ} (s : Scale v a b) (r : RationalLaw j) (hm : 13≤m)
    (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (T^2) (u:K)) (hX : U^3*(T+1)=T-1) :
    (Eqv v (T^2) (2*b+(m-6*a)/3) ∧ Eqv v (U^3-eps true) (b+m/6) ∧
      Log j (U^3-eps true) (-(1+a+b))) ∨
    (Eqv v (T^2) (6*a-m) ∧ Eqv v (U^3-eps false) (m/2-2*a) ∧
      Log j (U^3-eps false) (-(1+a+b))) := by
  have ha := s.ha
  have hb := s.hb
  have hs := s.sum
  have hk : 1≤1+a+b := by linarith
  rcases pole_square s r hm hp hf with ⟨hy,hl⟩|⟨hy,hl⟩
  · have hd : 0<(2*b+(m-6*a)/3)/2 := by linarith
    have he : U^3-eps true=2*T/(1+T) := by
      apply (eq_div_iff ((val_one v).add_ge hy.ge hd).ne).mpr
      simp only [eps,ite_true]
      linear_combination hX
    have hc : Log j 2 (-1) := by simpa using r 2 (by norm_num)
    obtain ⟨hv,hw⟩ := perturb hk hy hd (hl.down (by linarith)) s.two hc he
    exact Or.inl ⟨(hy.pow 2).shift (by norm_num;ring),hv.shift (by ring),hw⟩
  · have hd : 0<(m-6*a)/2 := by linarith
    have he : U^3-eps false=(-2)*T⁻¹/(1+T⁻¹) := by
      apply (eq_div_iff ((val_one v).add_ge hy.ge hd).ne).mpr
      simp only [eps,Bool.false_eq_true,ite_false]
      have ht := square_ne hf
      field_simp
      linear_combination hX
    have hc : Log j (-2) (-1) := by simpa using r (-2) (by norm_num)
    obtain ⟨hv,hw⟩ := perturb hk hy hd (hl.down (by linarith)) s.two.neg hc he
    have ht := hy.inv
    rw [inv_inv] at ht
    exact Or.inr ⟨(ht.pow 2).shift (by norm_num;ring),hv.shift (by ring),hw⟩

theorem flag_three_two (j : Lift v E) (hv : Normal v 3) (hz : z^2+z+1=0) (hm : 3≤m)
    (hx : Eqv v (U^3-eps l) m) (hl : Log j (U^3-eps l) (-2)) :
    Located j z U l (m-3/2+(if l then 1 else 0)) (m-3/2+(if l then 1 else 0)-2) := by
  have s : Scale v 0 1 := normal_at hv
  have r := rational_law j hv Nat.prime_three
  have e := eisen hz
  have h := flag_bound j s (Or.inr ⟨rfl,rfl⟩) hz (k:=2) (by norm_num) (by linarith) hx hl
    (fun ω h => root_diff j hv Nat.prime_three hz h) (cube_third s e.flip r) (cube_third s e r)
  have he : 1/2+(m-1)-2*feeAt 1 l=m-3/2+(if l then 1 else 0) := by
    unfold feeAt;split <;> ring
  rw [he] at h
  exact h

theorem pole_two {u : ℚ} (j : Lift v E) (hv : Normal v 2) (hz : z^2+z+1=0)
    (hm : 13≤m) (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (T^2) (u:K))
    (hX : U^3*(T+1)=T-1) :
    (Eqv v (T^2) ((m-6)/3) ∧ Located j z U true (m/6) (m/6-2)) ∨
    (Eqv v (T^2) (6-m) ∧ Located j z U false (m/2-2) (m/2-2-2)) := by
  have s : Scale v 1 0 := normal_at hv
  have hh := pole_shift s (rational_law j hv Nat.prime_two) hm hp hf hX
  norm_num at hh
  rcases hh with ⟨ht,hx,hl⟩|⟨ht,hx,hl⟩
  · exact Or.inl ⟨ht,flag_other_at j hv (by decide) hz (k:=2) (by norm_num) (by linarith) hx hl⟩
  exact Or.inr ⟨ht,flag_other_at j hv (by decide) hz (k:=2) (by norm_num) (by linarith) hx hl⟩

theorem pole_three {u : ℚ} (j : Lift v E) (hv : Normal v 3) (hz : z^2+z+1=0)
    (hm : 13≤m) (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (T^2) (u:K))
    (hX : U^3*(T+1)=T-1) :
    (Eqv v (T^2) (2+m/3) ∧ Located j z U true (m/6+1/2) (m/6+1/2-2)) ∨
    (Eqv v (T^2) (-m) ∧ Located j z U false (m/2-3/2) (m/2-3/2-2)) := by
  have s : Scale v 0 1 := normal_at hv
  have hh := pole_shift s (rational_law j hv Nat.prime_three) hm hp hf hX
  norm_num at hh
  rcases hh with ⟨ht,hx,hl⟩|⟨ht,hx,hl⟩
  · have h := flag_three_two j hv hz (by linarith) hx hl
    rw [ite_eq_left rfl,show 1+m/6-3/2+1=m/6+1/2 by ring] at h
    exact Or.inl ⟨ht,h⟩
  have h := flag_three_two j hv hz (by linarith) hx hl
  simp only [Bool.false_eq_true,ite_false,add_zero] at h
  exact Or.inr ⟨ht,h⟩

theorem pole_other {u : ℚ} {q : ℕ} (j : Lift v E) (hv : Normal v q) (hq : q.Prime)
    (h₂ : q≠2) (h₃ : q≠3) (hz : z^2+z+1=0)
    (hm : 13≤m) (hp : Eqv v (u:K) (-m)) (hf : Poles.fibre (T^2) (u:K))
    (hX : U^3*(T+1)=T-1) :
    (Eqv v (T^2) (m/3) ∧ Located j z U true (m/6) (m/6-1)) ∨
    (Eqv v (T^2) (-m) ∧ Located j z U false (m/2) (m/2-1)) := by
  have s : Scale v 0 0 := by simpa [At,h₂,h₃] using normal_at hv
  have hh := pole_shift s (rational_law j hv hq) hm hp hf hX
  norm_num at hh
  rcases hh with ⟨ht,hx,hl⟩|⟨ht,hx,hl⟩
  · exact Or.inl ⟨ht,flag_other_at j hv h₃ hz (k:=1) le_rfl (by linarith) hx hl⟩
  exact Or.inr ⟨ht,flag_other_at j hv h₃ hz (k:=1) le_rfl (by linarith) hx hl⟩

end FC.Dual24Local
#print axioms FC.Dual24Local.pole_two
#print axioms FC.Dual24Local.pole_three
#print axioms FC.Dual24Local.pole_other
