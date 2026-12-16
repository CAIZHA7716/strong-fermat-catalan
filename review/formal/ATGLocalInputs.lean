import ATGLocalEvaluation

/-! The current lattice cut out by all lower slots and all earlier
layers at the current slot. The next output is linear with respect
to the current evaluation, including after division by ξ. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace FC.Fibre.ATG.Local.Chart
open Jet FC.Positive
variable {A E : Type} [CommRing A] [Field E] {q : ℕ} {v : Val E}
    {p : Period A q v} (r : Chart p) (M : Pattern) (k j : ℕ) (u w : ℚ)

def inputs :=
  {z : A × A | p.shift (u-min u w) ∣ z.1 ∧ p.shift (w-min u w) ∣ z.2 ∧
    r.prior M k z.1 z.2 ∧ (j≠0 → p.θ (r.row k z.1 z.2)=0)}

def output (z : A × A) :=
  if j=0 then p.θ (r.row k z.1 z.2)
  else r.linear k (p.coeff (r.row k z.1 z.2)) z.2

theorem row_add (x y : A × A) (a b : A) :
    r.row k (a • x+b • y).1 (a • x+b • y).2 =
      p.fr k a*r.row k x.1 x.2+p.fr k b*r.row k y.1 y.2 := by
  simp only [row,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    map_add,map_mul]
  ring

theorem prior_succ (a b : A) :
    r.prior M (k+1) a b ↔ r.prior M k a b ∧
      (0<arity M k → r.vanishes k (arity M k) a b) := by
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),h k (by omega)⟩
  rintro ⟨h,hk⟩ i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
  · exact h i hl
  exact hk

theorem initial : Two (r.inputs M 0 0 u w) := by
  refine ⟨(p.shift (u-min u w),0),(0,p.shift (w-min u w)),?_⟩
  rintro ⟨x,y⟩
  constructor
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,_⟩
    exact ⟨a,b,by simp [mul_comm]⟩
  rintro ⟨a,b,he⟩
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,
    zero_add,add_zero] at h₁ h₂
  exact ⟨⟨a,h₁.trans (mul_comm _ _)⟩,⟨b,h₂.trans (mul_comm _ _)⟩,
    fun i hi => by omega,fun e => (e rfl).elim⟩

theorem first_cut : r.inputs M k 1 u w =
    {z | z∈r.inputs M k 0 u w ∧ r.output k 0 z=0} := by
  ext z
  simp [inputs,output,and_assoc]

variable [IsDomain A] (hξ : p.ξ≠0)

include hξ in
theorem reads (hf : Function.Bijective p.F) :
    Reads (p.eval hf k) (r.inputs M k j u w) (r.output k j) := by
  intro x hx y hy a b
  by_cases hj : j=0
  · simp only [output,hj,ite_true,row_add,map_add,map_mul]
    rfl
  have hr := r.row_add k x y a b
  rw [p.coeff_eq hξ (hx.2.2.2 hj),p.coeff_eq hξ (hy.2.2.2 hj)] at hr
  have he : p.coeff (r.row k (a • x+b • y).1 (a • x+b • y).2) =
      p.fr k a*p.coeff (r.row k x.1 x.2)+p.fr k b*p.coeff (r.row k y.1 y.2) := by
    rw [hr,show ∀ c d : A, p.fr k a*(p.ξ*c)+p.fr k b*(p.ξ*d)=
        p.ξ*(p.fr k a*c+p.fr k b*d) by intros;ring,p.coeff_mul hξ]
  simp only [output,hj,ite_false,he]
  simp only [linear,Prod.snd_add,Prod.smul_snd,smul_eq_mul,
    map_add,map_mul,Period.eval,RingHom.comp_apply]
  ring

include hξ in
theorem vanishes_iff (n : ℕ) (z : A × A) :
    r.vanishes k n z.1 z.2 ↔ p.θ (r.row k z.1 z.2)=0 ∧ (n=2 → r.output k 1 z=0) := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,?_⟩⟩
  · intro hn
    obtain ⟨c,hc,ht⟩ := h.2 hn
    simp only [output,one_ne_zero,ite_false,hc,p.coeff_mul hξ,ht]
  intro hn
  exact ⟨_,p.coeff_eq hξ h.1,h.2 hn⟩

include hξ in
theorem next_cut (hn : arity M k=2) :
    r.inputs M (k+1) 0 u w = {z | z∈r.inputs M k 1 u w ∧ r.output k 1 z=0} := by
  ext z
  simp [inputs,prior_succ,r.vanishes_iff k hξ,hn,and_assoc]

omit [IsDomain A] in
theorem next_one (hn : arity M k≠2) (hp : 0<arity M k) :
    r.inputs M (k+1) 0 u w=r.inputs M k 1 u w := by
  ext z
  simp [inputs,prior_succ,hp,vanishes,hn]

omit [IsDomain A] in
theorem next_zero (hn : arity M k=0) :
    r.inputs M (k+1) 0 u w=r.inputs M k 0 u w := by
  ext z
  simp [inputs,prior_succ,hn]

include hξ in
theorem generated (hf : Function.Bijective p.F) : Two (r.inputs M k j u w) := by
  have h0 (k : ℕ) : Two (r.inputs M k 0 u w) := by
    induction k with
    | zero => exact r.initial M u w
    | succ k ih =>
      have h1 : Two (r.inputs M k 1 u w) := by
        rw [first_cut]
        exact ih.cut (r.reads M k 0 u w hξ hf)
      by_cases hn : arity M k=2
      · rw [next_cut r M k u w hξ hn]
        exact h1.cut (r.reads M k 1 u w hξ hf)
      rcases Nat.eq_zero_or_pos (arity M k) with hz|hp
      · rwa [next_zero r M k u w hz]
      rwa [next_one r M k u w hn hp]
  by_cases hj : j=0
  · exact hj.symm ▸ h0 k
  rw [show r.inputs M k j u w=r.inputs M k 1 u w by ext z;simp [inputs,hj],first_cut]
  exact (h0 k).cut (r.reads M k 0 u w hξ hf)

end FC.Fibre.ATG.Local.Chart
#print axioms FC.Fibre.ATG.Local.Chart.reads
#print axioms FC.Fibre.ATG.Local.Chart.generated
