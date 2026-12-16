import PowerfulRead
import PowerfulRun

set_option autoImplicit false
namespace FC.Multiplicity
open Fibre
variable {k n a b c : ℕ}

theorem necessary (g : ATG.Principle)
    (hk : 3≤k) (hi : k≤5) (hn : 6≤n ∨ (n=5 ∧ 4≤k))
    (hp : Primitive (a^2) (b^k) (c^n)) : Thin b :=
  read g scanned hk hi (hn.imp_right fun h => ⟨h.1,h.2,hi⟩) hp

theorem all_cubic (g : ATG.Principle) (hn : 6≤n)
    (hp : Primitive (a^2) (b^3) (c^n)) : Thin b :=
  necessary g le_rfl (by decide) (Or.inl hn) hp

theorem fourth_fifth (g : ATG.Principle)
    (hp : Primitive (a^2) (b^4) (c^5)) : Thin b :=
  necessary g (by decide) (by decide) (Or.inr ⟨rfl,le_rfl⟩) hp

theorem fifth_fifth (g : ATG.Principle)
    (hp : Primitive (a^2) (b^5) (c^5)) : Thin b ∧ Thin c :=
  ⟨necessary g (by decide) le_rfl (Or.inr ⟨rfl,by decide⟩) hp,
   necessary g (by decide) le_rfl (Or.inr ⟨rfl,by decide⟩) (prim23 hp)⟩

end FC.Multiplicity
#print axioms FC.Multiplicity.necessary
#print axioms FC.Multiplicity.all_cubic
#print axioms FC.Multiplicity.fourth_fifth
#print axioms FC.Multiplicity.fifth_fifth
