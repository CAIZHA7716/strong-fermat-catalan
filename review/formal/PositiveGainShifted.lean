import PositiveGainRaw

/-! Shifted common-kernel transport. The first output at q times
the base frequency is tested after both lower layers. Composite q
is allowed, in particular the slot q=4 above the dyadic base. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FC.Positive
open Gain Jet
variable {E : Type} [Field E] {v : Jet.Val E} {Y Z R : E} {q : ℕ}
    {x a c d δ p : ℝ}

/-- The same representative is used in all slots below the contact
cutoff c. If the derivative vanishes, choose an ample finite proxy. -/
def Fixed (D : WithTop ℝ) (c δ : ℝ) := ↑δ=D ∨ (D=⊤ ∧ c+1≤δ)

theorem fixed_exists {D : WithTop ℝ} (h : ↑d ≤ D) (c : ℝ) :
    ∃ δ : ℝ, Fixed D c δ ∧ d≤δ := by
  by_cases ht : D=⊤
  · exact ⟨max (c+1) d,Or.inr ⟨ht,le_max_left _ _⟩,le_max_right _ _⟩
  obtain ⟨δ,hδ⟩ := WithTop.ne_top_iff_exists.mp ht
  exact ⟨δ,Or.inl hδ,WithTop.coe_le_coe.mp (h.trans_eq hδ.symm)⟩

theorem Fixed.le {D : WithTop ℝ} (e : Fixed D c δ) : ↑δ≤D := by
  rcases e with e|⟨rfl,_⟩
  · exact e.le
  · exact le_top

theorem Fixed.quot (e : Fixed (v Z) c δ) (hr : Eqv v R x) (hx : x≤c) :
    Approx (v (Z/R)) (δ-x) := by
  rcases e with e|⟨e,hd⟩
  · exact Or.inl (Eq.symm ((show Eqv v Z δ from e.symm).div hr))
  · right
    refine ⟨?_,by linarith only [hx,hd]⟩
    rw [div_eq_mul_inv,v.map_mul,e,top_add]

/-- R is the unbalanced lower shift. The common-kernel relation is
R*α+Z*β=0, so it is Transport for Z/R. The upper reading is restored
by subtracting q*x/2. The A,B evaluations at distinct slots may differ. -/
def ShiftedFirst (v : Jet.Val E) (q : ℕ) (Y Z : E) (x a : ℝ) :=
  ∃ R U A B : E, Eqv v R x ∧ Eqv v U 1 ∧ Transport v q (Z/R) A B ∧
    Eqv v ((Y-Y^q)*B+R^q*U*A) (a+q*x/2)

def upper (p c δ x : ℝ) :=
  min (c+e₂ p (δ-x)) (p*x+1+eY p (δ-x)) - p*x/2

theorem ShiftedFirst.bound (h : ShiftedFirst v q Y Z x a)
    (hq : 1≤q) (hy : Ge v Y c) (hc : 0≤c) (hx : x≤c) (hd : Fixed (v Z) c δ) :
    upper q c δ x ≤ a := by
  obtain ⟨R,U,A,B,hR,hU,hT,ha⟩ := h
  obtain ⟨hA,hB⟩ := hT.bounds (hd.quot hR hx)
  have hh : Ge v (Y-Y^q) c :=
    hy.sub ((pow_ge hy q).down (le_mul_of_one_le_left hc (by exact_mod_cast hq)))
  have hl := (hh.mul hB).down (min_le_left _ (((q:ℝ)*x+1)+eY q (δ-x)))
  have hr := (((hR.pow q).mul hU).ge.mul hA).down (min_le_right (c+e₂ q (δ-x)) _)
  exact sub_le_iff_le_add.mpr (WithTop.coe_le_coe.mp ((hl.add hr).trans_eq ha))

def pairJ (p c d x : ℝ) :=
  min (x/2+c/p) (min (x/2+d+1/p) (min (3*x/2+2/p) (d-x/2+(c+1)/p)))

theorem translated_J (hp : 2≤p) (c d x : ℝ) :
    pairJ p c d x=3*x/2 + Zero.J p (c-p*x) (d-x) := by
  have hp0 : p≠0 := by linarith
  rw [pairJ,Zero.J,← min_add_add_left,← min_add_add_left,← min_add_add_left]
  congr 1
  · field_simp;ring
  congr 1
  · ring
  congr 1
  field_simp;ring

theorem translated_upper (p c δ x : ℝ) :
    upper p c δ x=p*x/2+high p (c-p*x) (δ-x) := by
  rw [upper,high,← min_add_add_left,← min_sub_sub_right]
  congr 1 <;> ring

theorem pair_shift (hp : 2≤p) (hd : d≤δ) (c x : ℝ) :
    pairJ p c d x ≤ min x δ + upper p c δ x/p := by
  have hp0 : p≠0 := by linarith
  have hh := pair_first hp (sub_le_sub_right hd x)
    (le_refl (high p (c-p*x) (δ-x)))
  rw [translated_J hp,translated_upper,add_div,
    show p*x/2/p=x/2 by field_simp,
    show min x δ=x+min 0 (δ-x) by rw [← min_add_add_left,add_zero,add_sub_cancel]]
  linarith only [hh]

end FC.Positive
#print axioms FC.Positive.ShiftedFirst.bound
#print axioms FC.Positive.pair_shift
