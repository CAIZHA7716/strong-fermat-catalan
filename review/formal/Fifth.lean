import FifthCore
import HeightPQ

/-!
Soundness of the fifth-power computation. The modulus list, signs, bases and
range of exponents in the executable are exactly those in the proof.
-/
set_option autoImplicit false
namespace FC.Fifth
open Bits
open FC.Fifth.Order

theorem modular_of_eqn {a b c : ℕ} {s : Order} (m : ℕ) (h : eqn s a b c) :
    modular s m (a%m) (b%m) (c%m) = true := by
  cases s <;> simp only [eqn,modular,decide_eq_true_eq] at h ⊢ <;>
    rw [← Nat.add_mod,h]

theorem gcd_mod {b c : ℕ} (h : b.gcd c=1) (m : ℕ) :
    m.gcd ((b%m).gcd (c%m)) = 1 := by
  let d := m.gcd ((b%m).gcd (c%m))
  have dm : d ∣ m := Nat.gcd_dvd_left _ _
  have dg : d ∣ (b%m).gcd (c%m) := Nat.gcd_dvd_right _ _
  have db : d ∣ b := (Nat.dvd_mod_iff dm).mp (dvd_trans dg (Nat.gcd_dvd_left _ _))
  have dc : d ∣ c := (Nat.dvd_mod_iff dm).mp (dvd_trans dg (Nat.gcd_dvd_right _ _))
  have hh := Nat.dvd_gcd db dc
  rw [h] at hh
  exact Nat.eq_one_of_dvd_one hh

theorem base_mod (start i m : ℕ) :
    (base start (i%m))^5%m = (base start i)^5%m := by
  have h : base start (i%m)%m=base start i%m := by
    unfold base
    rw [Nat.add_mod, Nat.mul_mod 8, Nat.mod_mod,
      Nat.add_mod start (8*i) m, Nat.mul_mod 8 i m]
  rw [Nat.pow_mod,h,←Nat.pow_mod]

theorem allowed_of_solution {x start i c m : ℕ} {s : Order}
    (hg : ((base start i)^5).gcd c=1)
    (he : eqn s (x^2) ((base start i)^5) c) (hm : 0<m) :
    allowed s start m (c%m) (i%m) = true := by
  unfold allowed
  simp only [base_mod, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨gcd_mod hg m,List.any_eq_true.mpr ⟨x%m,List.mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
  rw [← Nat.pow_mod]
  exact modular_of_eqn m he

theorem positive_moduli : mods.all (fun m => decide (0 < m)) = true := by decide +kernel

theorem row_sound {x start i c k : ℕ} {s : Order} (hi : i < 2^k)
    (hp : Primitive (x^2) ((base start i)^5) c)
    (he : eqn s (x^2) ((base start i)^5) c)
    (h : rowOK k start (table k start s) c = true) : False := by
  have hbit : (intersect c (full k) (table k start s)).testBit i=true := by
    apply intersect_keeps (full_keeps hi)
    intro m hm
    have hm' : 0<m := of_decide_eq_true (List.all_eq_true.mp positive_moduli m hm)
    exact ⟨hm',periodic_keeps hm' hi (allowed_of_solution hp.2.2.2.2.2.1 he hm')⟩
  have hc := checked_bit h hbit
  have hn : base start i ≠ 0 := by
    intro e
    have hpos := hp.2.1
    simp [e] at hpos
  simp only [testCandidate,hn,ite_false] at hc
  exact pair_ok_sound hc hp

theorem scan_sound {x y c k : ℕ} {L : List ℕ} (hy : y < 8*2^k)
    (hc : c ∈ L) (hp : Primitive (x^2) (y^5) c) (h : scan L k=true) : False := by
  have hi : y/8 < 2^k := by omega
  have hs := List.all_eq_true.mp h (y%8) (List.mem_range.mpr (Nat.mod_lt y (by decide)))
  simp only [allSigns,one,Bool.and_eq_true] at hs
  have hb : y = base (y%8) (y/8) := (Nat.mod_add_div y 8).symm
  rw [hb] at hp
  rcases hp.2.2.2.2.2.2 with e|e|e
  · exact row_sound hi hp (s:=other) e (List.all_eq_true.mp hs.2 c hc)
  · exact row_sound hi hp (s:=fifth) e (List.all_eq_true.mp hs.1.2 c hc)
  · exact row_sound hi hp (s:=square) e (List.all_eq_true.mp hs.1.1 c hc)

theorem five_sound (short : scan shortValues 19=true) (long : scan longValues 17=true)
    {x y z q : ℕ} (hq : 7 ≤ q) (hp : Primitive (x^2) (y^5) (z^q))
    (box : Box (bits5 q) (x^2) (y^5) (z^q)) : False := by
  unfold Box mx bits5 at box
  by_cases h : 9 ≤ q
  · rw [ite_eq_left h] at box
    have hy : y < width 100 5 := width_ok (by decide) (by omega)
    exact scan_sound (by exact hy) (mem_powers (by decide) h (Or.inl rfl)
      hp.2.2.1 (by omega)) hp long
  · rw [ite_eq_right h] at box
    have hy : y < width 110 5 := width_ok (by decide) (by omega)
    exact scan_sound (by exact hy) (mem_powers (by decide) hq (Or.inr (by omega))
      hp.2.2.1 (by omega)) hp short

end FC.Fifth
#print axioms FC.Fifth.row_sound
#print axioms FC.Fifth.scan_sound
#print axioms FC.Fifth.five_sound
