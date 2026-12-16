import DJetMenus

/-! D: all ordinary and charged requests are compared with one
attained column. A free long flag is needed only at dyadic order three. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre.D.Root
open Jet Gain Spectral

variable {K E : Type} [Field K] [Field E] {A B C q t : ℕ} {g : ℝ}
  (r : D.Root K B C) (p : PlacesData K B C)

def data : EisenRows K Unit := ⟨r.z,fun _ => r.L,fun _ => r.R,r.hz⟩

def request (q t : ℕ) := r.data.allowedAt p (menu B C) (free C) () q t

def single (value : Evaluator Unit K) :=
  ∀ q, Nat.Prime q → ∀ t∈p.p.above q,
    ∃ (E : Type) (_ : Field E) (j : Lift (p.v q t) E),
      ∀ a, r.request p q t a → D.Computed j q a (value () q t a)

def available := ∃ value, r.single p value ∧
  r.data.comparison p d5 (menu B C) (free C) value

theorem getSample (h : D.Input A B C) (hq : q.Prime) (j : Lift (p.v q t) E)
    (upper : ∀ b, r.request p q t b → ∃ u, D.Computed j q b u ∧ u≤g) :
    r.Sample (p.v q t) q (Choice.normed d5 q g) := by
  refine ⟨E,_,j,?_,?_⟩
  · intro _ _ y hy hc
    obtain ⟨_,hv,he⟩ := upper (.inl y) ⟨hy,hc⟩
    exact hv.basic.read hq Positive.supported_d5.mass_pos he
  intro l hm y hy hc
  have hp : q∈p.p.S := by
    have ht := Nat.mem_primeFactors.mpr ⟨hq,Six.m_dvd hm,(h.measured_pos l).ne'⟩
    cases l
    · exact p.p.left ht
    · exact p.p.right ht
  rcases h.measured q l with hz|⟨h2,h3⟩|h₅
  · exact (Six.m_ne hm hz).elim
  · subst q
    have h₀ := hc.down (show 0≤depth 2 (Six.m 2 (side B C l)) l by
      norm_num [depth,Six.m,h3,Six.e₂])
    rw [Queries,ite_eq_left h3]
    cases l
    · obtain ⟨_,hv,he⟩ := upper (.inr (.inr (false,y,3/4)))
        ⟨hy,h₀,by norm_num,by rw [menuAt,ite_eq_left hp];exact .inr ⟨rfl,rfl,h3,rfl⟩⟩
      exact hv.special he
    · obtain ⟨_,hv,he⟩ := upper (.inr (.inl (true,y))) ⟨⟨hp,rfl,h3⟩,hy,h₀⟩
      exact hv.basic.read hq Positive.supported_d5.mass_pos he
  · have h₅' : 5≤Six.m q (side B C l) := by unfold Six.m;exact_mod_cast h₅
    obtain ⟨e1,_,h₀,_,hw⟩ := D.rows q l h₅'
    obtain ⟨_,hv,he⟩ := upper (.inr (.inr (l,y,weight q (Six.m q (side B C l)) l)))
      ⟨hy,hc.down (h₀.trans e1),hw,by rw [menuAt,ite_eq_left hp];exact .inl ⟨h₅,rfl⟩⟩
    rw [Queries,ite_eq_right (show (side B C l).factorization q≠3 by omega)]
    exact hv.basic.read hq Positive.supported_d5.mass_pos he

theorem chooseAt [CharZero K] (h : D.Input A B C) {value : Evaluator Unit K}
    (hs : r.single p value) (q t : ℕ) :
    ∃ a, q.Prime → t∈p.p.above q → r.request p q t a ∧
      r.Sample (p.v q t) q (Choice.normed d5 q (value () q t a)) := by
  classical
  by_cases ht : q.Prime ∧ t∈p.p.above q
  · obtain ⟨E,inst,j,hj⟩ := hs q ht.1 t ht.2
    have hf : Choice.FiniteMenu (menuAt p (menu B C) q) := by
      unfold menuAt;split
      · exact finite_menu B C q
      exact Choice.finite_empty
    obtain ⟨a,u,ha,⟨rfl,_⟩,hm⟩ := Choice.maximize (legal:=r.request p q t)
      (F:=fun a u => value () q t a=u ∧ D.Computed j q a u)
      (Choice.finite (eisen r.hz) hf _ _ _) (Choice.nonempty _ _ _ _ _ _)
      (fun a ha => ⟨_,rfl,hj a ha⟩)
    refine ⟨a,fun _ _ => ⟨ha,r.getSample p h ht.1 j ?_⟩⟩
    intro b hb
    obtain ⟨u,⟨_,hu⟩,h₁⟩ := hm b hb
    exact ⟨u,hu,h₁⟩
  exact ⟨.inl 0,fun hq hl => (ht ⟨hq,hl⟩).elim⟩

end FC.Fibre.D.Root
#print axioms FC.Fibre.D.Root.getSample
#print axioms FC.Fibre.D.Root.chooseAt
