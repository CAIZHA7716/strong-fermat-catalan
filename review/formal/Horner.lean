import Basis

/-! Exact integer interval arithmetic for binary homogeneous forms.
Coefficients are ordered by increasing powers of the first variable. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FC.Forms

abbrev Poly := List ℤ
abbrev Region := ℤ × ℤ

def val (u v : ℤ) : Poly → ℤ
  | [] => 0
  | a::L => a*v^L.length + u*val u v L

theorem val_snoc (u v a : ℤ) (L : Poly) :
    val u v (L++[a]) = v*val u v L + a*u^L.length := by
  induction L with
  | nil => simp [val]
  | cons b L ih =>
    simp only [List.cons_append,val,List.length_append,List.length_cons,List.length_nil,
      zero_add,ih,pow_succ]
    ring

theorem val_reverse (u v : ℤ) (L : Poly) :
    val v u L.reverse = val u v L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.reverse_cons,val_snoc,ih,List.length_reverse,val,add_comm]

theorem val_sign (u v : ℤ) (L : Poly) :
    val (-u) (-v) L = (-1)^ (L.length-1) * val u v L := by
  induction L with
  | nil => simp [val]
  | cons a L ih =>
    cases L with
    | nil => simp [val]
    | cons b L =>
      rw [val,ih]
      conv_rhs => rw [val]
      simp only [List.length_cons,Nat.add_sub_cancel]
      rw [neg_pow v]
      simp only [pow_succ]
      ring

theorem abs_sign (u v : ℤ) (L : Poly) :
    (val (-u) (-v) L).natAbs = (val u v L).natAbs := by
  simp [val_sign,Int.natAbs_mul,Int.natAbs_pow]

def bot (l r a b : ℤ) : ℤ := min (min (l*a) (r*a)) (min (l*b) (r*b))
def top (l r a b : ℤ) : ℤ := max (max (l*a) (r*a)) (max (l*b) (r*b))

theorem endpoint {x l r m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hx : l*m ≤ x ∧ x ≤ r*m) (t : ℤ) :
    min (l*t) (r*t) * (m*n) ≤ x*(t*n) ∧
    x*(t*n) ≤ max (l*t) (r*t) * (m*n) := by
  rw [min_mul_of_nonneg _ _ (mul_nonneg hm hn),max_mul_of_nonneg _ _ (mul_nonneg hm hn),
      show l*t*(m*n) = l*m*(t*n) by ring,show r*t*(m*n) = r*m*(t*n) by ring]
  rcases le_total 0 t with h|h
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 (mul_nonneg h hn)),
      le_trans (mul_le_mul_of_nonneg_right hx.2 (mul_nonneg h hn)) (le_max_right _ _)⟩
  · have hn' := mul_nonpos_of_nonpos_of_nonneg h hn
    exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hn'),
      le_trans (mul_le_mul_of_nonpos_right hx.1 hn') (le_max_left _ _)⟩

theorem corners {x y l r a b m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hx : l*m ≤ x ∧ x ≤ r*m) (hy : a*n ≤ y ∧ y ≤ b*n) :
    bot l r a b*(m*n) ≤ x*y ∧ x*y ≤ top l r a b*(m*n) := by
  unfold bot top
  rw [min_mul_of_nonneg _ _ (mul_nonneg hm hn),max_mul_of_nonneg _ _ (mul_nonneg hm hn)]
  have ha := endpoint hm hn hx a
  have hb := endpoint hm hn hx b
  rcases le_total 0 x with h|h
  · exact ⟨(min_le_left _ _).trans (ha.1.trans (mul_le_mul_of_nonneg_left hy.1 h)),
      (mul_le_mul_of_nonneg_left hy.2 h).trans (hb.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hb.1.trans (mul_le_mul_of_nonpos_left hy.2 h)),
      (mul_le_mul_of_nonpos_left hy.1 h).trans (ha.2.trans (le_max_left _ _))⟩

/-- Both endpoints are multiplied by d^degree. -/
def horner (l r d : ℤ) : Poly → Region
  | [] => (0,0)
  | a::L =>
    let (lo,hi) := horner l r d L
    let t := a*d^L.length
    (t+bot l r lo hi,t+top l r lo hi)

theorem horner_sound {u v l r d : ℤ} (hv : 0 ≤ v)
    (hx : l*v ≤ d*u ∧ d*u ≤ r*v) (L : Poly) :
    (horner l r d L).1 * v^(L.length-1) ≤ d^(L.length-1)*val u v L ∧
    d^(L.length-1)*val u v L ≤ (horner l r d L).2 * v^(L.length-1) := by
  induction L with
  | nil => simp [val,horner]
  | cons a L ih =>
    cases L with
    | nil => simp [val,horner,bot,top]
    | cons b L =>
      simp only [List.length_cons,Nat.add_sub_cancel] at ih ⊢
      have hc := corners hv (pow_nonneg hv _) hx ih
      rw [horner,val]
      simp only [List.length_cons,pow_succ]
      constructor <;> linarith only [hc.1,hc.2]

def pass (L : Poly) (cap l r d : ℤ) : Bool :=
  let t := horner l r d L
  let n := L.length-1
  decide (cap*d^n ≤ t.1*16^n ∨ cap*d^n ≤ -t.2*16^n)

theorem scale_lower {f g cap v d : ℤ} {n : ℕ} (hv : 16 ≤ v) (hd : 0 < d)
    (hc : 0 < cap) (h : cap*d^n ≤ g*16^n) (he : g*v^n ≤ d^n*f) : cap ≤ f := by
  have hx : 0 < cap*d^n := by positivity
  have hg : 0 ≤ g := by
    by_contra! hn
    have hneg := mul_nonpos_of_nonpos_of_nonneg hn.le (by positivity : (0:ℤ) ≤ 16^n)
    omega
  have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℤ)≤16) hv n) hg
  have ha := (h.trans hy).trans he
  rw [mul_comm cap] at ha
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < d^n)).mp ha

theorem pass_sound {u v cap l r d : ℤ} {L : Poly} (hv : 16 ≤ v) (hd : 0 < d)
    (hc : 0 < cap) (hx : l*v ≤ d*u ∧ d*u ≤ r*v) (h : pass L cap l r d = true) :
    cap ≤ ((val u v L).natAbs:ℤ) := by
  have hi := horner_sound (by omega : 0≤v) hx L
  rw [Int.natCast_natAbs]
  simp only [pass,decide_eq_true_eq] at h
  rcases h with hp|hp
  · exact (scale_lower hv hd hc hp hi.1).trans (le_abs_self _)
  · apply le_trans _ (neg_le_abs (val u v L))
    apply scale_lower hv hd hc hp
    rw [neg_mul,mul_neg]
    exact neg_le_neg hi.2

end FC.Forms
#print axioms FC.Forms.val_reverse
#print axioms FC.Forms.horner_sound
#print axioms FC.Forms.pass_sound
