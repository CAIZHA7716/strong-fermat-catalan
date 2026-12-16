import HeightSum24Marks

/-! The finite menu at one mark and one finite place. Keep ordinary
coordinates, zero-weight flag coordinates and positively charged
choices disjoint, even if a menu happens to contain weight zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace FC.Jet.Choice
open Fibre

abbrev Index (K : Type) := K ⊕ (Bool × K) ⊕ (Bool × K × ℝ)
abbrev Menu := Bool → ℝ → Prop

variable {K : Type} [Field K] {z w x A B k : K}
    {ν : Val K} {M : Menu} {extra : Prop}

def chart : Index K → K
  | .inl y => y
  | .inr (.inl (_,y)) => y
  | .inr (.inr (_,y,_)) => y

def weight : Index K → ℝ
  | .inr (.inr (_,_,r)) => r
  | _ => 0

def fee : Index K → ℝ
  | .inr (.inr (l,_,_)) => Test.cost (direction l)
  | _ => 0

def neutral : Index K → Prop
  | .inr (.inr _) => False
  | _ => True

def Legal (ν : Val K) (z w x : K) (M : Menu) (extra : Prop) : Index K → Prop
  | .inl y => Row z w x y ∧ Ge ν y 0
  | .inr (.inl (l,y)) => extra ∧ Flag z x l y ∧ Ge ν y 0
  | .inr (.inr (l,y,r)) => Flag z x l y ∧ Ge ν y 0 ∧ 0≤r ∧ M l r

def FiniteMenu (M : Menu) := ∀ l, {r | M l r}.Finite

theorem finite24 (b : ℕ) : FiniteMenu (menu24 b) := by
  intro l
  simp only [menu24,Set.ofPred_or,Set.ofPred_eq_eq_singleton]
  exact (Set.finite_singleton _).union ((Set.finite_singleton _).union
    ((Set.finite_singleton _).union (Set.finite_singleton _)))

theorem integral {a : Index K} (h : Legal ν z w x M extra a) :
    Ge ν (chart a) 0 ∧ 0≤weight a := by
  rcases a with y|⟨l,y⟩|⟨l,y,r⟩
  · exact ⟨h.2,le_rfl⟩
  · exact ⟨h.2.2,le_rfl⟩
  · exact ⟨h.2.1,h.2.2.1⟩

theorem xdir_finite (A B k : K) : {y | XDir A B k y}.Finite := by
  apply Set.Subsingleton.finite
  intro y hy t ht
  exact mul_right_cancel₀ hy.1 (hy.2.trans ht.2.symm)

theorem ydir_finite (A B k : K) : {y | YDir A B k y}.Finite :=
  xdir_finite B A k

theorem flags_finite (z x : K) (l : Bool) : {y | Flag z x l y}.Finite := by
  cases l <;> simp only [Flag,ite_true,Bool.false_eq_true,ite_false,Set.ofPred_or] <;>
    exact (ydir_finite _ _ _).union ((xdir_finite _ _ _).union (xdir_finite _ _ _))

theorem ordinary (ν : Val K) (A B : K) :
    ∃ y, (y*A=B ∨ y*B=A) ∧ Ge ν y 0 := by
  by_cases ha : A=0
  · exact ⟨0,Or.inr ((zero_mul B).trans ha.symm),Ge.zero _ _⟩
  by_cases hb : B=0
  · exact ⟨0,Or.inl ((zero_mul A).trans hb.symm),Ge.zero _ _⟩
  obtain ⟨a,ha'⟩ := Jet.finite ν ha
  obtain ⟨b,hb'⟩ := Jet.finite ν hb
  rcases le_total a b with ht|ht
  · exact ⟨B/A,Or.inl (div_mul_cancel₀ _ ha),(hb'.div ha').ge.down (sub_nonneg.mpr ht)⟩
  · exact ⟨A/B,Or.inr (div_mul_cancel₀ _ hb),(ha'.div hb').ge.down (sub_nonneg.mpr ht)⟩

theorem nonempty (ν : Val K) (z w x : K) (M : Menu) (extra : Prop) :
    {a | Legal ν z w x M extra a}.Nonempty := by
  obtain ⟨y,h,hy⟩ := ordinary ν (1-x) (z-w*x)
  exact ⟨.inl y,h,hy⟩

variable [CharZero K]

theorem rows_finite (pair : Eisen z w) (x : K) : {y | Row z w x y}.Finite := by
  have hn := Tail.row_ne pair x
  apply ((Set.finite_singleton ((z-w*x)/(1-x))).union
    (Set.finite_singleton ((1-x)/(z-w*x)))).subset
  intro y hy
  rcases hy with hy|hy
  · have ha : 1-x≠0 := by
      intro he
      rw [he,mul_zero] at hy
      exact (hn.resolve_left (not_not.mpr he)) hy.symm
    exact Or.inl ((eq_div_iff ha).mpr hy)
  · have hb : z-w*x≠0 := by
      intro he
      rw [he,mul_zero] at hy
      exact (hn.resolve_right (not_not.mpr he)) hy.symm
    exact Or.inr ((eq_div_iff hb).mpr hy)

theorem finite (pair : Eisen z w) (hm : FiniteMenu M) (ν : Val K) (x : K) (extra : Prop) :
    {a | Legal ν z w x M extra a}.Finite := by
  let plain (y : K) : Index K := .inl y
  let zero (l : Bool) (y : K) : Index K := .inr (.inl (l,y))
  let pay (l : Bool) (p : K × ℝ) : Index K := .inr (.inr (l,p))
  have h₁ := (rows_finite pair x).image plain
  have h₂ := Set.finite_iUnion fun l : Bool => (flags_finite z x l).image (zero l)
  have h₃ := Set.finite_iUnion fun l : Bool =>
    ((flags_finite z x l).prod (hm l)).image (pay l)
  apply (h₁.union (h₂.union h₃)).subset
  rintro (y|⟨l,y⟩|⟨l,y,r⟩) ha
  · exact Or.inl ⟨y,ha.1,rfl⟩
  · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨l,y,ha.2.1,rfl⟩))
  · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l,(y,r),⟨ha.1,ha.2.2.2⟩,rfl⟩))

end FC.Jet.Choice
#print axioms FC.Jet.Choice.finite24
#print axioms FC.Jet.Choice.nonempty
#print axioms FC.Jet.Choice.finite
