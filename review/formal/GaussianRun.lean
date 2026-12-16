import Fifth
set_option autoImplicit false
namespace FC
open Fifth

def gaussianBox : Bool :=
  (List.range 8).all fun start => one (powers 100 6 6) 17 start FC.Fifth.Order.fifth

theorem gaussian_sound (check : gaussianBox = true)
    {x y z : ℕ} (hp : Primitive (x^2) (y^5) (z^6))
    (he : x^2+z^6=y^5) (box : y^5 < 2^100) : False := by
  have hy : y < width 100 5 := width_ok (by decide) box
  have h8 : y < 8*2^17 := hy
  have hz : z^6 ∈ powers 100 6 6 :=
    mem_powers (by decide) (by decide) (Or.inr le_rfl) hp.2.2.1 (by omega)
  have hs := List.all_eq_true.mp check (y%8) (List.mem_range.mpr (Nat.mod_lt y (by decide)))
  have hi : y/8 < 2^17 := by omega
  have hb : y = base (y%8) (y/8) := (Nat.mod_add_div y 8).symm
  rw [hb] at hp he
  exact row_sound hi hp (s:=FC.Fifth.Order.fifth) he (List.all_eq_true.mp hs _ hz)

theorem gaussian_checked : gaussianBox = true := by native_decide

end FC
#print axioms FC.gaussian_sound
#print axioms FC.gaussian_checked
