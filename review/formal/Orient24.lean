import Band24
import BlockOrder

/-! Sorting the four blocks and then orienting the three pairs in
each block is a bijection on all 24 labels, including ties. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Jet
open Fibre Fibre.Test Gain

def flipBy (b l : Bool) := if b then !l else l

theorem flipTwice (b l : Bool) : flipBy b (flipBy b l)=l := by
  cases b <;> cases l <;> rfl

def atPlace (σ : Equiv.Perm (Fin 4)) (rev : Fin 4 → Fin 3 → Bool) :
    Equiv.Perm Quad where
  toFun i := (σ i.1,flipBy (rev i.1 i.2.2) i.2.1,i.2.2)
  invFun i := (σ.symm i.1,flipBy (rev (σ.symm i.1) i.2.2) i.2.1,i.2.2)
  left_inv := by rintro ⟨i,l,k⟩;simp [flipTwice]
  right_inv := by rintro ⟨i,l,k⟩;simp [flipTwice]

variable {K E : Type} [Field K] [Field E] [CharZero K]
    {v : Val K} {j : Lift v E} {J x : K}
    {X : Fin 4 → PairIdx 3 → K} {W : Fin 4 → K} {a b d : ℝ}

def Paired (X : Fin 4 → PairIdx 3 → K) :=
  ∀ i k, (X i (true,k))^3 = -((X i (false,k))^3)

def Near (j : Lift v E) (x : K) (l : Bool) (d : ℝ) :=
  Eqv v (x^3-eps l) d ∧ Log j (x^3-eps l) (-1)

omit [CharZero K] in
theorem near_flip {y : K} (h : Near j x false d) (e : y^3= -(x^3)) :
    Near j y true d := by
  have hh : y^3-eps true= -(x^3-eps false) := by rw [e];change -x^3-(-1)= -(x^3-1);ring
  unfold Near;rw [hh]
  exact ⟨h.1.neg,log_minus h.2 h.1.ne (by norm_num)⟩

theorem Split4.orient (p : Split4 J X W) (pairs : Paired X)
    (s : Scale v a b) (r : RationalLaw j) (σ : Equiv.Perm (Fin 4))
    (R : Fin 4 → Prop) (depth : Fin 4 → ℝ)
    (h : ∀ i, R i → Eqv v (W (σ i)-1) (depth i+a) ∧ a<depth i ∧
      Log j (W (σ i)-1) (-1)) :
    ∃ τ : Equiv.Perm Quad, ∀ i : Quad, (τ i).1=σ i.1 ∧
      (R i.1 → Near j (X (τ i).1 (τ i).2) i.2.1 (depth i.1)) := by
  classical
  have hpair (i : Fin 4) (k : Fin 3) :
      ∃ B : Bool, ∀ l, R i → Near j (X (σ i) (flipBy B l,k)) l (depth i) := by
    by_cases hi : R i
    · obtain ⟨hv,hd,hl⟩ := h i hi
      have e : ((X (σ i) (false,k))^3)^2=W (σ i) := by
        rw [← pow_mul];exact p.six _ _
      rw [← e] at hv hl
      rcases gap_sign s r hv (by linarith) hl with hh|hh
      · have h₀ : Near j (X (σ i) (false,k)) false (depth i) :=
          ⟨hh.1.shift (by ring),hh.2⟩
        refine ⟨false,?_⟩
        rintro (_|_) _
        · exact h₀
        · exact near_flip h₀ (pairs _ _)
      · rw [← pairs (σ i) k] at hh
        have h₀ : Near j (X (σ i) (true,k)) false (depth i) :=
          ⟨hh.1.shift (by ring),hh.2⟩
        refine ⟨true,?_⟩
        rintro (_|_) _
        · exact h₀
        · exact near_flip h₀ (by rw [pairs,neg_neg];rfl)
    exact ⟨false,fun _ hi' => (hi hi').elim⟩
  choose rev hrev using hpair
  exact ⟨atPlace σ rev,fun i => ⟨rfl,hrev i.1 i.2.2 i.2.1⟩⟩

end FC.Jet
#print axioms FC.Jet.Split4.orient
