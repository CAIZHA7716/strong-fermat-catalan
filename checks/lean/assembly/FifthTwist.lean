import FifthLifts

/- Common denominator descent for the two negative coefficients.
   The only local test is modulo four at the intermediate lift. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace SFC5.Twist
open FC.Mordell FC.CycloFive

variable {a b k p q d : ℤ} {x y : ℚ}

def NormCase (a b : ℤ) : Prop := b=5 ∨ b=125 ∧ 25 ∣ a
def Kind (d : ℤ) : Prop := d=1 ∨ d=5

theorem forward_kind (h : Kind d) : NormCase (5*d) (5*d^2) := by
  rcases h with rfl|rfl <;> norm_num [NormCase]

theorem main_kind (h : Kind d) : NormCase (-10*d) (5*d^2) := by
  rcases h with rfl|rfl <;> norm_num [NormCase]

theorem norm_lift (hk : NormCase a b) (hn : y ≠ 0)
    (he : y^2+a*y+b=k*x*y) (hc : curve a b y) :
    ∃ z : ℚ, free z ∧ curve a b z ∧ z^2+a*z+b=k*x*z := by
  rcases hk with rfl|⟨rfl,h⟩
  · push_cast at he
    obtain ⟨z,hz,hh,hr⟩ := cleaned hn he hc
    exact ⟨z,hz,hr,by push_cast;exact hh⟩
  · push_cast at he ⊢
    exact normalize_back hc h hn he

theorem cop (h : NormCase a b) (hh : IsCoprime p q) (hp : ¬(5:ℤ) ∣ p) :
    IsCoprime (p*q) (quad a b p q) := by
  rcases h with rfl|⟨rfl,_⟩
  · exact cop5 a hh hp
  · exact FC.CycloFive.cop_quad a hh hp

theorem lower (h : NormCase a b) (hy : free y) (he : y^2+a*y+b=k*x*y) :
    y.den ≤ x.den ∧ (x.den=y.den → y.num.natAbs=1) := by
  have rel := integral_relation he
  have hd : y.num*(y.den:ℤ) ∣ (x.den:ℤ) :=
    (cop h (reduced y) hy).dvd_of_dvd_mul_right ⟨k*x.num,rel.trans (mul_comm _ _)⟩
  have hm : y.num.natAbs*y.den ∣ x.den := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
  have hh := Nat.le_of_dvd x.den_pos hm
  have hu := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hy.nz)
  refine ⟨(Nat.le_mul_of_pos_left _ hu).trans hh,?_⟩
  intro e
  rw [e] at hh
  have := Nat.le_of_mul_le_mul_right (hh.trans_eq (one_mul _).symm) y.den_pos
  omega

def square4 (t : ℤ) := t%4=0 ∨ t%4=1
instance (t : ℤ) : Decidable (square4 t) := by unfold square4;infer_instance

theorem sq4 (t : ℤ) : square4 (t^2) := by
  have hh : t^2%4=(t%4)^2%4 := by rw [sq,sq,Int.mul_emod t t]
  unfold square4
  rw [hh]
  have hl : 0 ≤ t%4 := by omega
  have hu : t%4 < 4 := by omega
  generalize t%4=r at hl hu ⊢
  interval_cases r <;> decide

theorem local4 (h : Kind d) (hg : IsCoprime p q)
    (h₁ : square4 (-(p*q))) (h₂ : square4 (-(quad (5*d) (5*d^2) p q))) : False := by
  have pp : p ≡ p%4 [ZMOD 4] := by unfold Int.ModEq;simp
  have qq : q ≡ q%4 [ZMOD 4] := by unfold Int.ModEq;simp
  have hh : quad (5*d) (5*d^2) p q ≡ quad (5*d) (5*d^2) (p%4) (q%4) [ZMOD 4] :=
    ((pp.pow 2).add (((Int.ModEq.refl _).mul pp).mul qq)).add
      ((Int.ModEq.refl _).mul (qq.pow 2))
  unfold square4 at h₁ h₂
  rw [show -(p*q)%4= -((p%4)*(q%4))%4 from (pp.mul qq).neg] at h₁
  rw [show -(quad (5*d) (5*d^2) p q)%4 =
    -(quad (5*d) (5*d^2) (p%4) (q%4))%4 from hh.neg] at h₂
  have even : 2∣p%4 ∧ 2∣q%4 := by
    have hp : 0 ≤ p%4 ∧ p%4 < 4 := by omega
    have hq : 0 ≤ q%4 ∧ q%4 < 4 := by omega
    generalize p%4=m at hp h₁ h₂ ⊢
    generalize q%4=n at hq h₁ h₂ ⊢
    obtain ⟨hp,hp'⟩ := hp
    obtain ⟨hq,hq'⟩ := hq
    rcases h with rfl|rfl <;> interval_cases m <;> interval_cases n <;>
      revert h₁ h₂ <;> decide +kernel
  obtain ⟨m,n,e⟩ := hg
  have ht := dvd_add (dvd_mul_of_dvd_right (show 2∣p by omega) m)
    (dvd_mul_of_dvd_right (show 2∣q by omega) n)
  rw [e] at ht;omega

theorem positive_square (h : Kind d) (ha : a=5*d ∨ a= -10*d)
    (hf : free x) (hc : curve a (5*d^2) x) :
    0 < x ∧ ∃ u : ℚ, x=u^2 := by
  let B := 5*d^2
  have hn : NormCase a B := by
    rcases ha with rfl|rfl
    · exact forward_kind h
    · exact main_kind h
  have hs : IsSquare (x.num*(x.den:ℤ)*quad a B x.num x.den) := by
    apply Rat.isSquare_intCast_iff.mp
    obtain ⟨y,he⟩ := hc
    refine ⟨y*x.den^2,?_⟩
    unfold quad B
    push_cast
    rw [←coord x,←sq,mul_pow y,he]
    push_cast;ring
  obtain ⟨w,hw⟩ := hs
  rw [←sq] at hw
  have hg := reduced x
  obtain ⟨r,hr|hr⟩ := Int.sq_of_isCoprime (cop hn hg hf) hw
  · have e : (x.num:ℚ)*x.den=(r:ℚ)^2 := by exact_mod_cast hr
    have heq : x=((r:ℚ)/x.den)^2 := by
      rw [div_pow,←e,←coord]
      have hd : (x.den:ℚ)≠0 := by positivity
      field_simp
    exact ⟨lt_of_le_of_ne (heq.symm ▸ sq_nonneg _) hf.nz.symm,_,heq⟩
  have nr : r ≠ 0 := by
    intro h0
    rw [h0] at hr
    have hh := mul_ne_zero (Rat.num_ne_zero.mpr hf.nz) (Int.ofNat_ne_zero.mpr x.den_ne_zero)
    exact hh (by simpa using hr)
  have hQ : IsSquare (-(quad a B x.num x.den)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(w:ℚ)/r,?_⟩
    rw [Int.cast_neg,←sq,div_pow,eq_div_iff (by exact_mod_cast pow_ne_zero 2 nr)]
    rw [hr] at hw
    have he : ((-(r^2):ℤ):ℚ)*((quad a B x.num x.den:ℤ):ℚ)=(w:ℚ)^2 := by
      exact_mod_cast hw
    push_cast at he
    linarith only [he]
  obtain ⟨t,ht⟩ := hQ
  rw [←sq] at ht
  exfalso
  rcases ha with rfl|rfl
  · exact local4 h hg (by rw [hr,neg_neg];exact sq4 r) (ht.symm ▸ sq4 t)
  · unfold quad B at ht
    rcases h with rfl|rfl <;>
      nlinarith only [ht,hr,sq_nonneg x.num,sq_nonneg t,sq_pos_of_ne_zero nr,
        sq_nonneg (x.den:ℤ)]

end SFC5.Twist
#print axioms SFC5.Twist.positive_square
