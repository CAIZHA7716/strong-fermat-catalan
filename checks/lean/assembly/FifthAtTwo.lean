import FifthBox
import FifthSplit

/- Only the parity of s is needed. Use the fact that a square is zero
   or one modulo 4, then divide the three central equations by 4. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace SFC5.AtTwo
variable {a b d e g s t : ℤ}

theorem sq4 (x : ℤ) :
    ((2:ℤ) ∣ x ∧ (4:ℤ) ∣ x^2) ∨ (¬(2:ℤ) ∣ x ∧ (4:ℤ) ∣ x^2-1) := by
  by_cases h : (2:ℤ) ∣ x
  · refine Or.inl ⟨h,?_⟩
    obtain ⟨k,rfl⟩ := h
    exact ⟨k^2,by ring⟩
  · refine Or.inr ⟨h,?_⟩
    obtain ⟨k,hk⟩ : (2:ℤ) ∣ x-1 := by omega
    rw [show x=2*k+1 by omega]
    exact ⟨k^2+k,by ring⟩

theorem prod {x y : ℤ} (hx : ¬(2:ℤ) ∣ x) (hy : ¬(2:ℤ) ∣ y) :
    ¬(2:ℤ) ∣ x*y := by
  exact fun h => (Int.Prime.dvd_mul' (by decide : Nat.Prime 2) h).elim hx hy

theorem plain_parity (ho : ¬(2:ℤ) ∣ s)
    (h : (Coeff.mk a b d e g).square = line s t) :
    ¬(2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ (2:ℤ) ∣ d ∧ (2:ℤ) ∣ e ∧ (2:ℤ) ∣ g := by
  simp only [Coeff.square,line,Coeff.mk.injEq] at h
  obtain ⟨hA,hB,hC,_,hE⟩ := h
  ring_nf at hA hB hC hE
  have ha : ¬(2:ℤ) ∣ a := by have := sq4 a;omega
  have hb : (2:ℤ) ∣ b := by have := sq4 b;omega
  have hd : (2:ℤ) ∣ d := by have := sq4 d;omega
  have he : (2:ℤ) ∣ e := by
    have := dvd_mul_of_dvd_right hb a
    have := sq4 e
    omega
  have hg : (2:ℤ) ∣ g := by
    have := dvd_mul_of_dvd_left hb e
    have := sq4 d
    by_contra hh
    have := prod ha hh
    omega
  exact ⟨ha,hb,hd,he,hg⟩

theorem unit_parity (ho : ¬(2:ℤ) ∣ s)
    (h : (Coeff.mk a b d e g).square.timesU = line s t) :
    ¬(2:ℤ) ∣ t ∧ ¬(2:ℤ) ∣ a ∧ (2:ℤ) ∣ b+a ∧ (2:ℤ) ∣ d-a ∧
    (2:ℤ) ∣ e ∧ (2:ℤ) ∣ g := by
  have hh := invU h
  simp only [Coeff.square,Coeff.mk.injEq] at hh
  obtain ⟨hA,hB,hC,hD,hE⟩ := hh
  ring_nf at hA hB hC hD hE
  have ht : ¬(2:ℤ) ∣ t := by omega
  have ha : ¬(2:ℤ) ∣ a := by have := sq4 a;omega
  have hb : ¬(2:ℤ) ∣ b := by have := sq4 b;omega
  have hd : ¬(2:ℤ) ∣ d := by have := sq4 d;omega
  have he : (2:ℤ) ∣ e := by
    have := prod ha hb
    have := sq4 e
    omega
  have hg : (2:ℤ) ∣ g := by
    have := dvd_mul_of_dvd_right he b
    have := sq4 d
    have := sq4 a
    by_contra hh
    have := prod ha hh
    omega
  exact ⟨ht,ha,by omega,by omega,he,hg⟩

theorem odd_mul (ha : ¬(2:ℤ) ∣ a) (z : ℤ) : (2:ℤ) ∣ a*z-z := by
  rw [←sub_one_mul]
  exact dvd_mul_of_dvd_left (by omega) _

theorem mul_diff (h : (2:ℤ) ∣ b-e) (z : ℤ) : (2:ℤ) ∣ b*z-e*z := by
  rw [←sub_mul]
  exact dvd_mul_of_dvd_left h _

theorem plain (v : Coeff) (ho : ¬(2:ℤ) ∣ s) (h : v.square = line s t) :
    (8:ℤ) ∣ v.d ∧ (16:ℤ) ∣ v.d+5*v.g := by
  obtain ⟨a,b,d,e,g⟩ := v
  obtain ⟨ha,⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,⟨l,rfl⟩⟩ := plain_parity ho h
  simp only [Coeff.square,line,Coeff.mk.injEq] at h
  obtain ⟨_,hB,hC,_,hE⟩ := h
  ring_nf at hB hC hE
  obtain ⟨B,rfl⟩ : (2:ℤ) ∣ i := by have := odd_mul ha i;omega
  ring_nf at hB hC hE
  have ha4 : IsCoprime (4:ℤ) a := (cop_two ha).symm.pow_left (m:=2)
  obtain ⟨D,rfl⟩ : (4:ℤ) ∣ j := ha4.dvd_of_dvd_mul_left (by omega)
  ring_nf at hB hE
  obtain ⟨G,rfl⟩ : (4:ℤ) ∣ l := ha4.dvd_of_dvd_mul_left (by omega)
  ring_nf at hB hC hE
  have h₁ : (2:ℤ) ∣ B-k := by have := odd_mul ha B;have := sq4 k;omega
  have h₂ : (2:ℤ) ∣ D-k := by have := odd_mul ha D;have := sq4 B;omega
  have h₃ : (2:ℤ) ∣ G-k := by
    have := mul_diff h₁ k
    rw [←sq] at this
    have := odd_mul ha G
    have := sq4 k
    omega
  dsimp
  omega

theorem unit (v : Coeff) (ho : ¬(2:ℤ) ∣ s) (h : v.square.timesU = line s t) :
    ¬(2:ℤ) ∣ t ∧ (4:ℤ) ∣ v.e+v.g ∧ (32:ℤ) ∣ 2*v.a+3*v.b+v.d+2*(v.e+v.g) := by
  obtain ⟨a,b,d,e,g⟩ := v
  obtain ⟨ht,ha,⟨i,hi⟩,⟨j,hj⟩,⟨k,rfl⟩,⟨l,rfl⟩⟩ := unit_parity ho h
  have hb : b= -a+2*i := by omega
  have hd : d= a+2*j := by omega
  subst b d
  simp only [Coeff.square,Coeff.timesU,line,Coeff.mk.injEq] at h
  obtain ⟨_,hB,hC,_,hE⟩ := h
  ring_nf at hB hC hE
  obtain ⟨B,rfl⟩ : (2:ℤ) ∣ i := by have := odd_mul ha i;omega
  ring_nf at hB hC hE
  obtain ⟨D,rfl⟩ : (2:ℤ) ∣ j := by have := odd_mul ha j;omega
  ring_nf at hB hC hE
  have h1 : (2:ℤ) ∣ B-k := by have := odd_mul ha B;have := sq4 k;omega
  have h2 : (2:ℤ) ∣ D-k := by have := odd_mul ha D;have := odd_mul ha B;omega
  have h3 : (4:ℤ) ∣ l-k := by
    apply ((cop_two ha).symm.pow_left (m:=2)).dvd_of_dvd_mul_left
    rw [mul_sub]
    have := odd_mul ha k
    have := sq4 k
    omega
  have h4 : (8:ℤ) ∣ 3*B+D+k+l := by
    apply ((cop_two ha).symm.pow_left (m:=3)).dvd_of_dvd_mul_left
    ring_nf
    have hb : (2:ℤ) ∣ B*l-l^2 := by rw [sq];exact mul_diff (by omega) _
    have hd : (2:ℤ) ∣ D*k-k^2 := by rw [sq];exact mul_diff h2 _
    have he : (4:ℤ) ∣ k*l-k^2 := by rw [sq,←mul_sub];exact dvd_mul_of_dvd_right h3 _
    have hbk : (4:ℤ) ∣ B^2-k^2 := by have := sq4 B;have := sq4 k;omega
    have hlk : (4:ℤ) ∣ l^2-k^2 := by have := sq4 l;have := sq4 k;omega
    omega
  dsimp
  omega

end SFC5.AtTwo
#print axioms SFC5.AtTwo.plain_parity
#print axioms SFC5.AtTwo.unit_parity
#print axioms SFC5.AtTwo.plain
#print axioms SFC5.AtTwo.unit
