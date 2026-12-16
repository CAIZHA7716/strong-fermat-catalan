import ColumnChoiceMax

/-! One attainable column at each mark and place. A geometric
predicate F can be carried through selection, independently of
the algebraic equations used to read that column. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FC.Jet.Choice
open Fibre
variable {K E : Type} [Field K] [Field E] [CharZero K] {ν : Val K} {j : Lift ν E}
    {z w x : K} {M : Menu} {extra : Prop} {P : Gain.Profile} {q m : ℕ}
    {F : Index K → ℝ → Prop}

/-- The maximum ranges over one genuine raw result per legal
coordinate and weight. The witnesses need not be unique. -/
theorem best (hq : q.Prime) (hs : Positive.Supported P) (pair : Eisen z w)
    (hm : FiniteMenu M)
    (get : ∀ a, Legal ν z w x M extra a → ∃ r, F a r ∧ Computed j P q a r) :
    ∃ a r, Legal ν z w x M extra a ∧ F a r ∧ Computed j P q a r ∧
      Columns j P q z w x M (normed P q r) ∧ Extra j P q z x extra (normed P q r) := by
  obtain ⟨a,r,ha,hr,hmax⟩ := maximize (F:=fun a r => F a r ∧ Computed j P q a r)
    (finite pair hm ν x extra) (nonempty ν z w x M extra) get
  refine ⟨a,r,ha,hr.1,hr.2,assemble ?_⟩
  intro b hb
  obtain ⟨t,ht,hle⟩ := hmax b hb
  exact ht.2.read hq hs.mass_pos hle

theorem best24 (hq : q.Prime) (pair : Eisen z w)
    (get : ∀ a, Legal ν z w x (menu24 m) False a →
      ∃ r, F a r ∧ Computed j Gain.f q a r) :
    ∃ a r, Legal ν z w x (menu24 m) False a ∧ F a r ∧ Computed j Gain.f q a r ∧
      Columns j Gain.f q z w x (menu24 m) (normed Gain.f q r) := by
  obtain ⟨a,r,ha,hf,hc,h,_⟩ := best hq Positive.supported_f pair (finite24 m) get
  exact ⟨a,r,ha,hf,hc,h⟩

def empty : Menu := fun _ _ => False
theorem finite_empty : FiniteMenu empty := by intro l;simp [empty]

omit [CharZero K] in
theorem plain {a : Index K} (h : Legal ν z w x empty False a) :
    ∃ y, a=.inl y ∧ Row z w x y ∧ Ge ν y 0 := by
  rcases a with y|⟨l,y⟩|⟨l,y,r⟩
  · exact ⟨y,rfl,h⟩
  · exact False.elim h.1
  · exact False.elim h.2.2.2

/-- Away from the support, the selected weight is exactly zero.
The same raw value supplies all the uncharged chart readings. -/
theorem off (hq : q.Prime) (hs : Positive.Supported P) (pair : Eisen z w)
    (get : ∀ y, Row z w x y → Ge ν y 0 →
      ∃ r, F (.inl y) r ∧ Computed j P q (.inl y) r) :
    ∃ y r, Row z w x y ∧ Ge ν y 0 ∧ F (.inl y) r ∧ Computed j P q (.inl y) r ∧
      ∀ b, Row z w x b → Ge ν b 0 → Zero.Reading j b P q (normed P q r) := by
  have available : ∀ a, Legal ν z w x empty False a → ∃ r, F a r ∧ Computed j P q a r := by
    intro a ha
    obtain ⟨y,rfl,hy,h₀⟩ := plain ha
    exact get y hy h₀
  obtain ⟨a,r,ha,hf,hc,h,_⟩ := best hq hs pair finite_empty available
  obtain ⟨y,rfl,hy,h₀⟩ := plain ha
  exact ⟨y,r,hy,h₀,hf,hc,h.zero⟩

end FC.Jet.Choice
#print axioms FC.Jet.Choice.best
#print axioms FC.Jet.Choice.best24
#print axioms FC.Jet.Choice.off
