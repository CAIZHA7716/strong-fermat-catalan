import ATGLocalShiftLattice

/-! Compare the full sets of values, including conditions on all
earlier slots. Initial inputs are two arbitrary numerators in A and
the two independent signed shifts before removing the common scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace FC.Fibre.ATG.Local.Thick
open Jet FC.Positive
variable {A C E : Type} [CommRing A] [CommRing C] [Field E] {q : ℕ}
    {v : Val E} {p : Period A q v} (T : Thick p C)

def shifted (s : C) (u w : ℚ) (a b : A) (k : ℕ) :=
  T.input u a k+s*T.input w b k

def eligible (X : ℕ → C) (M : Pattern) (k j : ℕ) (m : ℝ) :=
  (∀ i, i<k → 0<arity M i → T.cut (X i) (arity M i)) ∧
    ∃ x, T.read (X k) j x ∧ Eqv v x m

def rawValues (s : C) (M : Pattern) (k j : ℕ) (u w : ℚ) : Set ℝ :=
  { m | ∃ a b, T.eligible (T.shifted s u w a b) M k j m }

theorem same_scale (s : C) (d : ℚ) (a b : A) (k : ℕ) :
    T.shifted s d d a b k=T.signed d k*T.output s k a b := by
  simp only [shifted,input,output,emb,RingHom.comp_apply]
  ring

variable {T} {s : C} {r : Chart p} {u w d : ℚ} {a b a' b' : A}

theorem change_scale (s : C) (ha : T.input u a=T.input d a') (hb : T.input w b=T.input d b') :
    T.shifted s u w a b=T.shifted s d d a' b' := by
  funext k
  rw [shifted,ha,hb,shifted]

variable (he : s=T.ι r.s+T.eps r.D)

include he in
theorem same_eligible (M : Pattern) (k : ℕ) {j : ℕ} (hj : j<2) (d : ℚ) (a b : A) (m : ℝ) :
    T.eligible (T.shifted s d d a b) M k j m ↔
      r.prior M k a b ∧ r.layer k j a b (m-(q:ℝ)^k*d) := by
  rw [eligible,Chart.prior]
  apply and_congr
  · have h (i : ℕ) :
        T.cut (T.shifted s d d a b i) (arity M i) ↔ r.vanishes i (arity M i) a b := by
      rw [T.same_scale,T.scaled_cut (T.signed_value d i).ne,cut_eq he]
    simp only [h]
  simp only [T.same_scale,T.scaled_read (T.signed_value d k),layer_eq he k hj]

include he in
theorem raw_eq (M : Pattern) (k : ℕ) {j : ℕ} (hj : j<2) (u w : ℚ) :
    T.rawValues s M k j u w=r.values M k j u w := by
  ext m
  constructor
  · rintro ⟨a,b,hab⟩
    obtain ⟨a',ha,ha'⟩ := T.lower_input (min_le_left u w) a
    obtain ⟨b',hb,hb'⟩ := T.lower_input (min_le_right u w) b
    rw [change_scale s ha' hb',same_eligible he M k hj] at hab
    exact ⟨a',b',ha,hb,hab⟩
  rintro ⟨a,b,ha,hb,hab⟩
  obtain ⟨a',ha'⟩ := T.raise_input (min_le_left u w) ha
  obtain ⟨b',hb'⟩ := T.raise_input (min_le_right u w) hb
  exact ⟨a',b',by rw [change_scale s ha' hb',same_eligible he M k hj];exact hab⟩

include he in
theorem raw_least {t : Template q} (ht : r.Represents t) (M : Pattern) (hm : M∈patterns)
    (k : ℕ) (hk : k≤2) (j : ℕ) (hj : j<arity M k) (u w : ℚ) :
    IsLeast (T.rawValues s M k j u w) (t.pivot M k j u w) := by
  have hl : j<2 := by
    obtain ⟨ha,hbc⟩ := Finset.mem_product.mp hm
    obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hc' := Finset.mem_range.mp hc
    unfold arity at hj
    split_ifs at hj <;> omega
  rw [raw_eq he M k hl]
  exact ht M hm k hk j hj u w

end FC.Fibre.ATG.Local.Thick
#print axioms FC.Fibre.ATG.Local.Thick.raw_eq
#print axioms FC.Fibre.ATG.Local.Thick.raw_least
