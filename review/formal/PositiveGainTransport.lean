import PositiveGainZero

/-! Pair transport at zero weight. The hypotheses are residue
congruences, a common-kernel equation and two upper outputs.
Both min estimates are deduced from them. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Positive
open Jet

variable {E : Type} [Field E] {v : Jet.Val E} {q : ℕ}
    {A B U T X Y Z : E} {r c a b δ : ℝ}

theorem Approx.le {D : WithTop ℝ} (h : Approx D δ) : ↑δ ≤ D := by
  rcases h with h|⟨h,_⟩
  · exact h.le
  · rw [h]; exact le_top

theorem pow_ge (h : Ge v U r) (q : ℕ) : Ge v (U^q) (q*r) := by
  unfold Ge at *
  rw [v.map_pow,← nsmul_eq_mul,WithTop.coe_nsmul]
  exact nsmul_le_nsmul_right h q

theorem move (h : Ge v U r) (hA : Ge v (A-U^q) 1) :
    Ge v A (min 1 (q*r)) := by
  have hh := (hA.down (min_le_left 1 (q*r))).add
    ((pow_ge h q).down (min_le_right 1 (q*r)))
  simpa only [sub_add_cancel] using hh

theorem residual (hq : Nat.Prime q) (hy : Ge v Y c) (hc : 0≤c) :
    Ge v (Y-Y^q) c :=
  hy.sub ((pow_ge hy q).down (le_mul_of_one_le_left hc (by exact_mod_cast hq.one_lt.le)))

/-- A and B are the evaluations at the upper frequency of the two
inputs constrained at the base. The congruences use val(θ₁ ξ)=1. -/
def Transport (v : Jet.Val E) (q : ℕ) (Z A B : E) : Prop :=
  ∃ α β : E, Ge v α 0 ∧ Ge v β 0 ∧ α+Z*β=0 ∧
    Ge v (A-α^q) 1 ∧ Ge v (B-β^q) 1

theorem Transport.bounds (h : Transport v q Z A B) (hd : Approx (v Z) δ) :
    Ge v A (eY q δ) ∧ Ge v B (e₂ q δ) := by
  obtain ⟨α,β,hα,hβ,hz,hA,hB⟩ := h
  have hev : v α=v (Z*β) := by rw [eq_neg_of_add_eq_zero_left hz,v.map_neg]
  have hαd : Ge v α δ := hd.le.trans ((product_ge hβ Z).trans_eq hev.symm)
  have hβd : Ge v β (-δ) := by
    rcases hd with hd|⟨_,hδ⟩
    · have hh : Ge v (Z*β) 0 := (show (↑(0:ℝ):WithTop ℝ) ≤ v α from hα).trans_eq hev
      simpa only [zero_sub] using hh.cancel (show Eqv v Z δ from hd.symm)
    · exact hβ.down (by linarith)
  have hm {X : E} {r : ℝ} (h : Ge v X 0) (h' : Ge v X r) : Ge v X (max 0 r) := by
    unfold Ge at *
    rw [WithTop.coe_max]
    exact max_le h h'
  exact ⟨move (hm hα hαd) hA,move (hm hβ hβd) hB⟩

def FirstOutput (v : Jet.Val E) (q : ℕ) (Y Z : E) (a : ℝ) : Prop :=
  ∃ A B U : E, Transport v q Z A B ∧ Eqv v U 1 ∧
    Eqv v ((Y-Y^q)*B + U*A) a

theorem FirstOutput.bound (h : FirstOutput v q Y Z a) (hq : Nat.Prime q)
    (hy : Ge v Y c) (hc : 0≤c) (hd : Approx (v Z) δ) : high q c δ ≤ a := by
  obtain ⟨A,B,U,hT,hU,ha⟩ := h
  obtain ⟨hA,hB⟩ := hT.bounds hd
  have h₁ := (residual hq hy hc).mul hB
  have h₂ := hU.ge.mul hA
  have he : Ge v ((Y-Y^q)*B + U*A) (high q c δ) :=
    (h₁.down (min_le_left _ _)).add (h₂.down (min_le_right _ _))
  exact WithTop.coe_le_coe.mp ((show (↑(high q c δ):WithTop ℝ)≤_ from he).trans_eq ha)

/-- The term R is integral in general. If the derivative has
valuation below -1/q, the common kernel gives a refinement
R=G+X with a factor of valuation one in G and a relation for X. -/
def LastOutput (v : Jet.Val E) (q : ℕ) (Y Z : E) (b : ℝ) : Prop :=
  ∃ A B R : E, Transport v q Z A B ∧ Ge v R 0 ∧ Eqv v (R+Z*B) b ∧
    (v Z < ↑((-1:ℝ)/q) →
      ∃ U G X : E, Eqv v U 1 ∧ Ge v G 1 ∧ R=G+X ∧
        U*X=(Y-Y^q)*(Z⁻¹)^q*A)

theorem next_derivative {p : ℝ} (hp : 2≤p) (δ : ℝ) :
    highNext p δ ≤ δ+e₂ p δ := by
  have hp0 : 0<p := by linarith
  unfold highNext e₂
  split
  · next hd =>
    have h := (div_le_iff₀ hp0).mp hd
    rcases le_total δ 0 with he|he
    · have hh := mul_le_mul_of_nonneg_right hp (neg_nonneg.mpr he)
      rw [max_eq_right (neg_nonneg.mpr he)]
      rcases min_choice 1 (p*(-δ)) with h₀|h₀ <;> rw [h₀] <;> linarith
    · rw [max_eq_left (neg_nonpos.mpr he),mul_zero,min_eq_right zero_le_one]
      linarith
  · next hd =>
    have h := (lt_div_iff₀ hp0).mp (lt_of_not_ge hd)
    have hδ : δ≤0 := (lt_of_not_ge hd).le.trans (by
      exact (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) hp0).le)
    rw [max_eq_right (neg_nonneg.mpr hδ),min_eq_left (by linarith : 1≤p*(-δ))]
    exact (min_le_right _ _).trans_eq (add_comm _ _)

theorem LastOutput.bound (h : LastOutput v q Y Z b) (hq : Nat.Prime q)
    (hy : Ge v Y 0) (hd : Approx (v Z) δ) : highNext q δ ≤ b := by
  obtain ⟨A,B,R,ht,hr,hb,hker⟩ := h
  obtain ⟨ha,hB⟩ := ht.bounds hd
  have hp : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  have h₁ : Ge v (Z*B) (highNext q δ) :=
    ((show Ge v Z δ from hd.le).mul hB).down (next_derivative hp δ)
  have h₂ : Ge v R (highNext q δ) := by
    unfold highNext
    split
    · exact hr
    · next he =>
      have hp0 : (0:ℝ)<q := by linarith
      have hn := lt_of_not_ge he
      have hδ := hn.trans (div_neg_of_neg_of_pos (by norm_num) hp0)
      have heq : Eqv v Z δ := by
        rcases hd with hd|⟨_,hq⟩
        · exact hd.symm
        · linarith
      obtain ⟨U,G,X,hU,hG,rfl,hX⟩ := hker (by
        rw [show v Z=↑δ from heq]; exact WithTop.coe_lt_coe.mpr hn)
      have hA : Ge v A 0 := ha.down (by
        unfold eY;rw [max_eq_left hδ.le,mul_zero,min_eq_right zero_le_one])
      have hx : Ge v (U*X) (q*(-δ)) := by
        rw [hX]
        simpa only [zero_add,add_zero] using
          ((residual hq hy le_rfl).mul (heq.inv.pow q).ge).mul hA
      exact (hG.down ((min_le_right _ _).trans (by linarith))).add
        ((hx.cancel hU).down (min_le_left _ _))
  exact WithTop.coe_le_coe.mp
    ((show (↑(highNext q δ):WithTop ℝ)≤_ from h₂.add h₁).trans_eq hb)

open Gain Fibre Fibre.Test
variable {P : Profile} {s : Column P q} {K : Type} [Field K] {ν : Jet.Val K}
    {j : Jet.Lift ν E} {y : K} {w S g : ℝ} {dir : Direction}

def Column.pairOutputs (s : Column P q) (v : Jet.Val E) (Y Z : E) : Prop :=
  ∀ u∈Set.Ico 1 (q:ℝ), Zero.orderAt P u=2 → 0<Zero.orderAt P (q*u) →
    FirstOutput v q Y Z (s.read u 1 0 0) ∧
    (Zero.orderAt P (q*u)=2 → LastOutput v q Y Z (s.read u 1 1 0))

theorem Column.pairOutputs.controls (h : s.pairOutputs v Y Z) (hq : Nat.Prime q)
    (hy : Ge v Y 0) : s.controls (v Y) (v Z) := by
  intro u hu hi hj δ hd
  obtain ⟨hf,hl⟩ := h u hu hi hj
  exact ⟨fun _ hc hc' => hf.bound hq hc' hc hd, fun he => (hl he).bound hq hy hd⟩

theorem Column.pairOutputs.jet (h : s.pairOutputs j.w (j.φ y) (j.φ y*j.L y))
    (hq : Nat.Prime q) (hy : Ge ν y 0) : s.controls (ν y) (j.w (j.φ y*j.L y)) := by
  rw [← j.compatible y]
  exact h.controls hq (hy.map j)

theorem Column.no_overlap (s : Column P q) (v : Jet.Val E) (Y Z : E)
    (he : ∀ z : ℝ, q≤z → Zero.orderAt P z=0) : s.pairOutputs v Y Z := by
  intro u hu _ hj
  rw [he _ (le_mul_of_one_le_right (by positivity) hu.1)] at hj
  exact False.elim (lt_irrefl _ hj)

theorem Column.large (s : Column P q) (v : Jet.Val E) (Y Z : E)
    (hs : Supported P) (hq : 5≤q) : s.pairOutputs v Y Z :=
  s.no_overlap v Y Z fun _ hz =>
    outside hs (Or.inr ((show (5:ℝ)≤q by exact_mod_cast hq).trans hz))

theorem Column.outputs.active (h : s.outputs j.w (j.φ y) (j.φ y*j.L y))
    (hu : s.uniform) (hf : S≤Test.cost dir) (hg : (s.amount w-S*w)/(mass P:ℝ)≤g) :
    Reading j y P q dir w g := ⟨s,S,h.jet,hu,hf,hg⟩

theorem Column.outputs.zero (h : s.outputs j.w (j.φ y) (j.φ y*j.L y))
    (hu : s.uniform) (hq : Nat.Prime q) (hy : Ge ν y 0)
    (ht : s.pairOutputs j.w (j.φ y) (j.φ y*j.L y)) (hg : s.amount 0/(mass P:ℝ)≤g) :
    Zero.Reading j y P q g := ⟨s,h.jet,hu,ht.jet hq hy,hg⟩

theorem Column.outputs.raw_active (h : s.outputs j.w (j.φ y) (j.φ y*j.L y))
    {raw : ℕ → ℕ → ℝ} {i : ℕ} (hu : s.uniform) (hq : Nat.Prime q)
    (hf : S≤Test.cost dir) (hr : raw q i=(s.amount w-S*w)*lg q) :
    Reading j y P q dir w (FeeBridge.perUnit P raw q i) :=
  raw_reading hq h.jet hu hf hr

theorem Column.outputs.raw_zero (h : s.outputs j.w (j.φ y) (j.φ y*j.L y))
    {raw : ℕ → ℕ → ℝ} {i : ℕ} (hu : s.uniform) (hq : Nat.Prime q) (hy : Ge ν y 0)
    (ht : s.pairOutputs j.w (j.φ y) (j.φ y*j.L y))
    (hr : raw q i=s.amount 0*lg q) : Zero.Reading j y P q (FeeBridge.perUnit P raw q i) :=
  Zero.raw_reading hq h.jet hu (ht.jet hq hy) hr

end FC.Positive
#print axioms FC.Positive.Transport.bounds
#print axioms FC.Positive.FirstOutput.bound
#print axioms FC.Positive.LastOutput.bound
#print axioms FC.Positive.Column.outputs.raw_active
#print axioms FC.Positive.Column.outputs.raw_zero
