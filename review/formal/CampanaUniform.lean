import CampanaFold

/-! All hyperbolic triples reduce to two explicit comparisons in
CampanaFold.Inputs. No exact power or signature classification is used. -/
set_option autoImplicit false
namespace FC.Campana
variable {R i j k : ℕ}

def Bounded (R i j k : ℕ) : Prop :=
  ∀ A B C : ℕ, Primitive A B C → Full R i A → Full R j B → Full R k C →
    mx A B C < cap R

theorem Bounded.swap12 (x : Bounded R i j k) : Bounded R j i k := by
  intro A B C h a b c
  have t := x _ _ _ (prim12 h) b a c
  unfold mx at t ⊢;omega

theorem Bounded.swap23 (x : Bounded R i j k) : Bounded R i k j := by
  intro A B C h a b c
  have t := x _ _ _ (prim23 h) a c b
  unfold mx at t ⊢;omega

theorem Inputs.sorted (x : Inputs) (hr : 0<R) (hi : 2 ≤ i)
    (hij : i ≤ j) (hjk : j ≤ k) (hh : Hyper i j k) : Bounded R i j k := by
  intro A B C h a b c
  by_cases hs : i=2
  · subst i
    have hj : 3 ≤ j := by
      by_contra! hj
      have : j=2 := by omega
      subst j;unfold Hyper at hh;omega
    by_cases hj3 : j=3
    · subst j;unfold Hyper at hh
      exact x.seven_bound hr h a b (c.weaken (by omega))
    have hk : 5 ≤ k := by
      by_contra! hk
      have : j=4 := by omega
      subst j;unfold Hyper at hh;omega
    exact x.five_bound hr h a (b.weaken (by omega)) (c.weaken hk)
  have hk : 4 ≤ k := by
    by_contra! hk
    have : i=3 := by omega
    have : j=3 := by omega
    subst i;subst j;unfold Hyper at hh;omega
  exact x.fold hr h (a.weaken (by omega)) (b.weaken (by omega)) (c.weaken hk)

theorem Inputs.uniform (x : Inputs) (hr : 0<R) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hk : 2 ≤ k) (hh : Hyper i j k) : Bounded R i j k := by
  rcases le_total i j with hij|hji
  · rcases le_total j k with hjk|hkj
    · exact x.sorted hr hi hij hjk hh
    rcases le_total i k with hik|hki
    · exact (x.sorted hr hi hik hkj hh.swap23).swap23
    exact (x.sorted hr hk hki hij hh.swap23.swap12).swap12.swap23
  rcases le_total i k with hik|hki
  · exact (x.sorted hr hj hji hik hh.swap12).swap12
  rcases le_total j k with hjk|hkj
  · exact (x.sorted hr hj hjk hki hh.swap12.swap23).swap23.swap12
  exact (x.sorted hr hk hkj hji hh.swap12.swap23.swap12).swap12.swap23.swap12

theorem Inputs.same_fifths (x : Inputs) {a b c : ℕ} (hp : Primitive (a^2) (b^5) (c^5)) :
    mx (a^2) (b^5) (c^5) < 2^32768 := by
  have t := x.five_bound (by decide : 0<1) hp (full_pow 1 2 a)
    ((full_pow 1 5 b).weaken (by decide)) (full_pow 1 5 c)
  simpa only [cap,one_pow,mul_one] using t

end FC.Campana
#print axioms FC.Campana.Inputs.uniform
#print axioms FC.Campana.Inputs.same_fifths
