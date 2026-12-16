import CampanaNorm
import CampanaLedger

/-! The squared height bound for (3,3,4) uses only (2,3,7).
Inputs are the two unformalized comparisons. Each permissible comparison
is spelled out in CampanaLedger. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace FC.Campana
variable {A B C U V W R : ℕ}

structure Inputs : Prop where
  seven : ∀ {R A B C : ℕ}, 0<R → Primitive A B C →
    Full R 2 A → Full R 3 B → Full R 7 C → Resolved (lg (max B C)) (lg R)
  five : ∀ {R A B C : ℕ}, 0<R → Primitive A B C →
    Full R 2 A → Full R 4 B → Full R 5 C → Resolved (lg (max B C)) (lg R)

theorem Inputs.seven_bound (x : Inputs) (hr : 0<R) (hp : Primitive A B C)
    (ha : Full R 2 A) (hb : Full R 3 B) (hc : Full R 7 C) :
    mx A B C < cap R := (x.seven hr hp ha hb hc).height hp hr

theorem Inputs.five_bound (x : Inputs) (hr : 0<R) (hp : Primitive A B C)
    (ha : Full R 2 A) (hb : Full R 4 B) (hc : Full R 5 C) :
    mx A B C < cap R := (x.five hr hp ha hb hc).height hp hr

theorem fold_identity (p : Primitive U V W) :
    mx U V W=2 ∨ ∃ Z : ℕ, 0<Z ∧ AddRel (Z^2) (4*(U*V)) (W^2) ∧
      mx U V W ≤ max Z W := by
  obtain ⟨hu,hv,_,hc,_,_,h|h|h⟩ := p
  · subst W
    rcases lt_trichotomy U V with hl|hl|hl
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl.le
      exact Or.inr ⟨t,by omega,Or.inl (by ring),by unfold mx;omega⟩
    · subst V
      rw [Nat.gcd_self] at hc
      left;unfold mx;omega
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl.le
      exact Or.inr ⟨t,by omega,Or.inl (by ring),by unfold mx;omega⟩
  · subst V
    exact Or.inr ⟨U+(U+W),by omega,Or.inr (Or.inr (by ring)),by unfold mx;omega⟩
  · subst U
    exact Or.inr ⟨V+W+V,by omega,Or.inr (Or.inr (by ring)),by unfold mx;omega⟩

theorem Inputs.fold_square (x : Inputs) (hr : 0<R) (hp : Primitive U V W)
    (hu : Full R 3 U) (hv : Full R 3 V) (hw : Full R 4 W) :
    (mx U V W)^2 < 4*cap R := by
  rcases fold_identity hp with ht|⟨Z,hz,he,hm⟩
  · rw [ht];have := cap_large hr;omega
  obtain ⟨pu,pv,pw,_,cu,cv,_⟩ := hp
  obtain ⟨d,a,b,c,hd,hg,ha,hb,hc,pr⟩ := normalize (by positivity) (by positivity)
    (by positivity) he
  have cd : d ∣ W^2 := ⟨c,hc⟩
  have cp : Nat.Coprime (U*V) W := Nat.Coprime.mul_left cu cv
  have h4 : d ∣ 4 := (Nat.Coprime.coprime_dvd_left cd
    (cp.pow_right 2).symm).dvd_of_dvd_mul_right ⟨b,hb⟩
  have hds := (supported_four R).of_dvd h4
  have hf := hu.mul hv pu pv
  have hbc := ((supported_four R).full 3).mul hf (by decide) (by positivity)
  have hw' : Full R 7 (W^2) := (hw.pow 2).weaken (by decide)
  have lt := x.seven_bound hr pr ((full_pow R 2 Z).unscale hd pr.1 hds ha)
    (hbc.unscale hd pr.2.1 hds hb) (hw'.unscale hd pr.2.2.1 hds hc)
  have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt hd)
    (Nat.mul_le_mul_right (cap R) (Nat.le_of_dvd (by decide) h4))
  have hza : Z^2 ≤ d*mx a b c := ha.le.trans (Nat.mul_le_mul_left _ (by unfold mx;omega))
  have hwc : W^2 ≤ d*mx a b c := hc.le.trans (Nat.mul_le_mul_left _ (by unfold mx;omega))
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hm 2)
  rcases le_total Z W with h|h
  · rw [max_eq_right h];exact hwc.trans_lt hlt
  rw [max_eq_left h];exact hza.trans_lt hlt

theorem Inputs.fold (x : Inputs) (hr : 0<R) (hp : Primitive U V W)
    (hu : Full R 3 U) (hv : Full R 3 V) (hw : Full R 4 W) :
    mx U V W < cap R := by
  have hx := x.fold_square hr hp hu hv hw
  by_contra! h
  have hh : 4*cap R ≤ (mx U V W)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by have := cap_large hr;omega) h
  exact hx.not_ge hh

end FC.Campana
#print axioms FC.Campana.Inputs.fold_square
