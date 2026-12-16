import ATGLocalMinima

/-! H, the upper bound from one column. Each earlier *requested*
layer contributes one unit at a later slot. Missing layers cost
nothing. This is sharper than the squared guard for nonvanishing. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FC.Fibre.ATG.Local
open Jet FC.Positive
variable {A E : Type} [CommRing A] [Field E] {q : ℕ} {v : Val E}

def count (M : Pattern) (k : ℕ) : ℝ :=
  ∑ i∈Finset.range k, (arity M i:ℝ)

namespace Period
variable (p : Period A q v) (hf : Function.Bijective p.F) (M : Pattern)

def block (k : ℕ) := ∏ i∈Finset.range k, (p.divisor hf i)^arity M i

theorem block_dvd {i k : ℕ} (hi : i<k) :
    p.ξ^arity M i ∣ p.fr i (p.block hf M k) := by
  rw [block,map_prod]
  have h := Finset.dvd_prod_of_mem (fun a => p.fr i (p.divisor hf a ^arity M a))
    (Finset.mem_range.mpr hi)
  rwa [map_pow,p.image_divisor] at h

theorem block_value (hq : Nat.Prime q) (hv : Eqv v (q:E) 1) (k : ℕ) :
    Eqv v (p.θ (p.fr k (p.block hf M k))) (count M k) := by
  rw [block,map_prod,map_prod,count]
  suffices ∀ s : Finset ℕ, s⊆Finset.range k →
      Eqv v (∏ i∈s,p.θ (p.fr k (p.divisor hf i ^ arity M i)))
        (∑ i∈s,(arity M i:ℝ)) from this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _;simp [Eqv,v.map_one]
  | @insert i s hi ih =>
    intro hs
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hik := Finset.mem_range.mp (hs (Finset.mem_insert_self i s))
    have he : p.fr k (p.divisor hf i)=p.fr (k-i) p.ξ := by
      conv_lhs => arg 1; arg 2; rw [← Nat.add_sub_of_le hik.le]
      rw [p.fr_add,p.image_divisor]
    apply Eqv.mul _ (ih (Finset.Subset.trans (Finset.subset_insert i s) hs))
    rw [map_pow,map_pow,he]
    simpa only [mul_one] using (p.contact hq hv (k:=k-i) (by omega)).pow (arity M i)

end Period
namespace Chart
variable {p : Period A q v} (r : Chart p) (hf : Function.Bijective p.F)
    (M : Pattern) (k j : ℕ)

theorem prior_block (a b : A) :
    r.prior M k (p.block hf M k*a) (p.block hf M k*b) := by
  intro i hi hn
  have hd := p.block_dvd hf M hi
  have hz : p.θ (p.fr i (p.block hf M k))=0 :=
    (p.ker _).mpr (dvd_trans (dvd_pow_self _ (Nat.ne_of_gt hn)) hd)
  refine ⟨by rw [row_mul,map_mul,hz,zero_mul],?_⟩
  intro he
  rw [he] at hd
  obtain ⟨d,hd⟩ := hd
  refine ⟨p.ξ*d*r.row i a b,by rw [row_mul,hd]; ring,?_⟩
  simp only [linear,map_mul,hz,p.zero,mul_zero,zero_mul,add_zero]

def cancel (p : Period A q v) (hf : Function.Bijective p.F) (k j : ℕ) : A :=
  if j=0 then 1 else p.divisor hf k

theorem at_current {a b : A} {m : ℝ} (h : Eqv v (p.θ (r.row k a b)) m) :
    r.layer k j (cancel p hf k j*a) (cancel p hf k j*b) m := by
  by_cases hj : j=0
  · simpa only [layer,hj,ite_true,cancel,one_mul] using h
  simp only [layer,hj,ite_false,cancel]
  refine ⟨r.row k a b,by rw [row_mul,p.image_divisor],?_⟩
  simpa only [linear,map_mul,p.image_divisor,p.zero,zero_mul,mul_zero,add_zero] using h

variable {r M k j} {t : Template q}

theorem Represents.single (h : r.Represents t) (hq : Nat.Prime q) (hv : Eqv v (q:E) 1)
    (hf : Function.Bijective p.F) (hm : M∈patterns) (hk : k≤2) (hj : j<arity M k)
    (u w : ℚ) {a b : A} (ha : p.shift (u-min u w) ∣ a) (hb : p.shift (w-min u w) ∣ b)
    {m : ℝ} (he : Eqv v (p.θ (r.row k a b)) m) :
    t.pivot M k j u w ≤ count M k + m + (q:ℝ)^k*(min u w:ℚ) := by
  apply (h M hm k hk j hj u w).2
  refine ⟨_,_,dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ha (cancel p hf k j)) _,
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hb (cancel p hf k j)) _,
    r.prior_block hf M k _ _,?_⟩
  rw [add_sub_cancel_right,add_comm]
  exact (r.at_current hf k j he).mul (p.block_value hf M hq hv k)

theorem Represents.unit_bound (h : r.Represents t) (hq : Nat.Prime q)
    (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F)
    (hm : M∈patterns) (hk : k≤2) (hj : j<arity M k) (x : ℚ) (hx : 0≤x) :
    t.shift M k j x ≤ count M k + (q:ℝ)^k*x/2 := by
  rw [Template.shift,ite_eq_left (And.intro hk hj),FC.Positive.balanced]
  have hm' : min (x/2) (-(x/2))= -(x/2) := min_eq_right (by linarith)
  have ha : p.shift (x/2-min (x/2) (-(x/2))) ∣ p.shift x := by
    rw [hm',show x/2- -(x/2)=x by ring]
  have he : Eqv v (p.θ (r.row k (p.shift x) 0)) ((q:ℝ)^k*x) := by
    rw [row,map_zero,mul_zero,add_zero,p.mapped (p.brShift _ hx)]
    simpa only [Nat.cast_pow] using (p.order _ hx).pow (q^k)
  have hh := h.single hq hv hf hm hk hj _ _ ha (dvd_zero _) he
  rw [hm',Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] at hh
  exact hh.trans_eq (by ring)

theorem Represents.other_bound (h : r.Represents t) (hq : Nat.Prime q)
    (hv : Eqv v (q:E) 1) (hf : Function.Bijective p.F)
    (hm : M∈patterns) (hk : k≤2) (hj : j<arity M k) (x : ℚ) (hx : 0≤x)
    {c : ℝ} (hc : Eqv v r.Y c) :
    t.shift M k j x ≤ count M k + c - (q:ℝ)^k*x/2 := by
  rw [Template.shift,ite_eq_left (And.intro hk hj),FC.Positive.balanced]
  have hm' : min (x/2) (-(x/2))= -(x/2) := min_eq_right (by linarith)
  have hb : p.shift (-(x/2)-min (x/2) (-(x/2))) ∣ 1 := by
    rw [hm',sub_self,p.shift0]
  have he : Eqv v (p.θ (r.row k 0 1)) c := by
    rw [row,map_zero,map_one,mul_one,zero_add]
    exact hc
  have hh := h.single hq hv hf hm hk hj _ _ (dvd_zero _) hb he
  rw [hm',Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] at hh
  exact hh.trans_eq (by ring)

end Chart
end FC.Fibre.ATG.Local
#print axioms FC.Fibre.ATG.Local.Chart.Represents.unit_bound
#print axioms FC.Fibre.ATG.Local.Chart.Represents.other_bound
