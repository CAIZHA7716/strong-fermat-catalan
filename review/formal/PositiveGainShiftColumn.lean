import PositiveGainShifted

/-! Rational shifted output equations suffice. Both upper slots are
derived from the same derivative Z. The completion to real shifts is
performed on the interval x ≤ c, where the quotient is integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Positive
open Gain Jet Set Filter Topology
variable {E : Type} [Field E] {v : Jet.Val E} {Y Z : E}
    {P : Profile} {q k : ℕ} {x c δ u : ℝ} {s : Column P q}

theorem mesh_le (hx : 0≤x) (n : ℕ) : (mesh x n:ℝ)≤x := by
  by_cases hn : n=0
  · simpa [mesh,hn] using hx
  have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [mesh,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  exact (div_le_iff₀ hn').mpr (Nat.floor_le (mul_nonneg hx hn'.le))

theorem extend_below (hx : 0≤x) (hxc : x≤c) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t : ℚ, 0≤t → (t:ℝ)≤c → f t≤g t) : f x≤g x := by
  have ht : Tendsto (fun n => (mesh x n:ℝ)) atTop (𝓝 x) := by
    simpa only [mesh,Rat.cast_div,Rat.cast_natCast,Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop hx).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply le_of_tendsto_of_tendsto' ((hf.tendsto x).comp ht) ((hg.tendsto x).comp ht)
  intro n
  exact h (mesh x n) (by unfold mesh; positivity) ((mesh_le hx n).trans hxc)

def Column.shifted (s : Column P q) (v : Jet.Val E) (Y Z : E) :=
  ∀ u∈Ico 1 (q:ℝ), Zero.orderAt P u=2 →
    ∀ k : ℕ, 1≤k → k≤2 → Zero.orderAt P ((q:ℝ)^k*u)=1 →
    ∀ x : ℚ, 0≤x → Ge v Y (x:ℝ) →
      ShiftedFirst v (q^k) Y Z (x:ℝ) (s.read u k 0 x)

def Template.shifted (t : Template q) (P : Profile) (v : Jet.Val E) (Y Z : E) :=
  ∀ a∈used P q, a.1=2 → ∀ k : ℕ, 1≤k → k≤2 → arity a k=1 →
    ∀ x : ℚ, 0≤x → Ge v Y (x:ℝ) →
      ShiftedFirst v (q^k) Y Z (x:ℝ) (t.shift a k 0 x)

theorem Template.shifted.column {t : Template q} (h : t.shifted P v Y Z) :
    (t.column P).shifted v Y Z := by
  intro u hu h₀ k hk hk' hn x hx hY
  rw [t.rat]
  exact h (pattern P q u) ⟨u,hu,rfl⟩ h₀ k hk hk'
    ((arity_eq P q u hk').trans hn) x hx hY

theorem Column.shifted.at_upper (h : s.shifted v Y Z) (hq : 2≤q)
    (hu : u∈Ico 1 (q:ℝ)) (h₀ : Zero.orderAt P u=2) (hk : 1≤k) (hk' : k≤2)
    (hn : Zero.orderAt P ((q:ℝ)^k*u)=1) (hy : Ge v Y c) (hd : Fixed (v Z) c δ)
    (hx : 0≤x) (hxc : x≤c) :
    upper ((q:ℝ)^k) c δ x ≤ s.layers u k x := by
  apply extend_below hx hxc (f:=upper ((q:ℝ)^k) c δ)
    (by unfold upper e₂ eY;fun_prop) (s.layers_cont hu hk')
  intro t ht htc
  have ha := (h u hu h₀ k hk hk' hn t ht (hy.down htc)).bound
    (Nat.one_le_pow k q (by omega)) hy (hx.trans hxc) htc hd
  simpa only [Nat.cast_pow,Column.layers,hn,Finset.sum_range_one] using ha

theorem Column.original.at_lower (h : s.original (v Y) (v Z)) (hs : Supported P)
    (hu : u∈Ico 1 (q:ℝ)) (h₀ : Zero.orderAt P u=2)
    (hy : Ge v Y c) (hd : Fixed (v Z) c δ) (hx : 0≤x) (hxc : x≤c) :
    min x δ ≤ s.layers u 0 x := by
  have hl := (h.lower hy hd.le).real hs.sorted hu (by decide : 0≤(2:ℕ)) hx
  simp only [pow_zero,one_mul,h₀,branch,ite_true] at hl
  rw [← min_assoc,min_eq_left ((min_le_left _ _).trans (show x≤2*c-x by linarith))] at hl
  exact hl

theorem Column.shifted.pair (h : s.shifted v Y Z) (ho : s.original (v Y) (v Z))
    (hq : 2≤q) (hs : Supported P) (hu : u∈Ico 1 (q:ℝ))
    (h₀ : Zero.orderAt P u=2) (h₁ : Zero.orderAt P ((q:ℝ)*u)=1)
    (hy : Ge v Y c) (hd : Fixed (v Z) c δ) (hx : 0≤x) (hxc : x≤c) :
    pairJ q c δ x ≤ s.layers u 0 x + s.layers u 1 x/q := by
  have hm := h.at_upper hq hu h₀ le_rfl (by decide) (by simpa only [pow_one] using h₁)
    hy hd hx hxc
  rw [pow_one] at hm
  exact (pair_shift (by exact_mod_cast hq : (2:ℝ)≤q) (le_refl δ) c x).trans
    (add_le_add (ho.at_lower hs hu h₀ hy hd hx hxc)
      (div_le_div_of_nonneg_right hm (by positivity)))

end FC.Positive
#print axioms FC.Positive.Template.shifted.column
#print axioms FC.Positive.Column.shifted.at_upper
#print axioms FC.Positive.Column.shifted.pair
