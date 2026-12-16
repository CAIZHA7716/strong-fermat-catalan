import Jet12Base

/-! The negative reciprocal interchanges the two signs of the
contact. Orient each of six pairs locally, allowing unrelated choices
at other places. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace FC.Fibre.Project12
open Jet Infinity12

def switch (r : Fin 6 → Bool) : Equiv.Perm (PairIdx 6) where
  toFun i := (flipBy (r i.2) i.1,i.2)
  invFun i := (flipBy (r i.2) i.1,i.2)
  left_inv := by rintro ⟨l,i⟩;simp [flipTwice]
  right_inv := by rintro ⟨l,i⟩;simp [flipTwice]

variable {K : Type} [Field K] {v : Val K} {x y J : K} {a b m : ℝ}
    {u : ℚ} {l : Bool} {X : PairIdx 6 → K}

def Opposed (X : PairIdx 6 → K) :=
  ∀ i, (X (true,i))^3= -((X (false,i))^3)⁻¹

theorem eps_flip (l : Bool) : (eps (!l):K)= -(eps l) := by
  cases l <;> simp [eps]

theorem opposite (ht : Eqv v x 0) (hy : y= -x⁻¹)
    (hd : Eqv v (x-eps l) m) : Eqv v (y-eps (!l)) m := by
  have he : y-eps (!l)=eps l*(x-eps l)/x := by
    rw [hy,eps_flip]
    cases l <;> simp only [eps,Bool.false_eq_true,ite_false,ite_true] <;> field_simp [ht.ne] <;> ring
  rw [he];exact (((eps_val v l).mul hd).div ht).shift (by ring)

theorem root_unit (s : Scale v a b) (hf : root J x) (hj : Eqv v J m) (hm : 0≤m) :
    Eqv v x 0 := by
  have h := root_order (c:=0) s hf (hj.shift (show m=m-0 by ring))
  rw [max_eq_left (by linarith only [s.ha,hm])] at h
  have he : |Gauss.ord v x|=0 := by linarith
  exact Eqv.shift (show Eqv v x (Gauss.ord v x) from Gauss.finite _ (root_ne hf))
    (abs_eq_zero.mp he)

theorem close_choice (s : Scale v a b) (hf : root J x)
    (hj : Eqv v J m) (hm : 4≤m) :
    ∃ l : Bool, Eqv v (x^3-eps l) (m/2) := by
  have hx := root_unit s hf hj (by linarith)
  have h₆ := (s.four.mul hj).mul (hx.pow 6)
  unfold root at hf
  rw [← hf,show x^6=(x^3)^2 by ring] at h₆
  have hg := (h₆.root (by decide)).shift (show (2*a+m+((6:ℕ):ℝ)*0)/((2:ℕ):ℝ)=a+m/2 by norm_num;ring)
  rcases sign_deep hg s.two (by linarith only [hm,s.hb,s.sum]) with h|h
  · exact ⟨false,h.1.shift (by ring)⟩
  refine ⟨true,?_⟩
  change Eqv v (x^3-(-1)) (m/2)
  rw [sub_neg_eq_add]
  exact h.2.shift (by ring)

theorem orient (s : Scale v a b) (o : Orbit u X) (pair : Opposed X)
    (hj : Eqv v (u:K) m) (hm : 4≤m) :
    ∃ τ : Equiv.Perm (PairIdx 6), ∀ i, Eqv v ((X (τ i))^3-eps i.1) (m/2) := by
  choose rev h using fun i => close_choice s (o.eqn (false,i)) hj hm
  refine ⟨switch rev,?_⟩
  rintro ⟨l,i⟩
  have h₁ := h i
  have hu : Eqv v ((X (false,i))^3) 0 := ((root_unit s (o.eqn (false,i)) hj (by linarith)).pow 3).shift (by simp)
  have h₂ := opposite hu (pair i) h₁
  change Eqv v ((X (flipBy (rev i) l,i))^3-eps l) (m/2)
  cases e : rev i <;> rw [e] at h₁ h₂ <;> cases l <;> first | exact h₁ | exact h₂

end FC.Fibre.Project12
#print axioms FC.Fibre.Project12.orient
