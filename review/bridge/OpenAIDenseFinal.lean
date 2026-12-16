import OpenAIDenseDescent
import OpenAIDenseSound
import PowerfulCofactor
import PowerfulRead
import Deep24Exception
import LiteratureSigns

/-! The arithmetic consequence of the descent has no geometric hypotheses.
It applies with either sign on the last power. -/
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1800000
namespace FCBridge.Dense
open FC FC.Fibre OAI.NumberTheory.Beal.Edwards.Dense

variable {a b c d k : ℕ}

theorem short (h : Primitive (a^2) (b^3) (d^5))
    (hd : 2≤d) (hm : Refined.Orders 2 d)
    (hh : max (b^3) (d^5) ≤ 2^288) : False := by
  obtain ⟨ha,hb,_,hg⟩ := Papers.bases (by decide) (by decide) (by decide) h
  have he : ∃ z y : ℤ,z.natAbs=d ∧ y.natAbs=b ∧ z^5+y^3+(a:ℤ)^2=0 := by
    rcases h.2.2.2.2.2.2 with h'|h'|h'
    · have e : (a:ℤ)^2+(b:ℤ)^3=(d:ℤ)^5 := by exact_mod_cast h'
      exact ⟨-(d:ℤ),b,by simp,rfl,by linarith⟩
    · have e : (a:ℤ)^2+(d:ℤ)^5=(b:ℤ)^3 := by exact_mod_cast h'
      exact ⟨d,-(b:ℤ),rfl,by simp,by linarith⟩
    have e : (b:ℤ)^3+(d:ℤ)^5=(a:ℤ)^2 := by exact_mod_cast h'
    exact ⟨-(d:ℤ),-(b:ℤ),by simp,by simp,by linarith⟩
  obtain ⟨z,y,hz,hy,he'⟩ := he
  have bad : Bad z y := by
    have hd' : d<2^58 := width_ok (b:=289) (e:=5) (by decide) (by omega)
    refine ⟨by omega,?_,by omega,by omega,?_,?_,a,ha,he'⟩
    · rw [hz]
      exact Multiplicity.Primorial.necessary (by omega) hm hd'
    · simpa [Int.gcd,hz,hy] using (show d.gcd b=1 from hg.symm)
    · simpa only [height,hz,hy,max_comm] using hh
  obtain ⟨_,_,_,_,o⟩ := descent bad
  exact Search.impossible o

/-- A 3-full base need not be any proper power. -/
theorem full_fifth (g : ATG.Geometric) (hd : 2≤d) (hm : Refined.Orders 3 d)
    (hp : Primitive (a^2) (b^3) (d^5)) : False := by
  have h := (Thirteen.Dual.Uniform.fifth_height g hm hp).1
  apply short hp hd (Multiplicity.weaken hm (by decide))
  unfold Box mx at h
  omega

theorem by_five (g : ATG.Geometric) (hk : 3≤k) (hc : 2≤c)
    (hp : Primitive (a^2) (b^3) (c^(k*5))) : False := by
  rw [pow_mul] at hp
  exact full_fifth g (hc.trans (Nat.le_self_pow (by omega) _)) (Refined.order_ge hk c) hp

theorem tenth_large (hc : 2≤c) (hp : Primitive (a^2) (b^3) (c^10)) :
    2^288 < max (b^3) (c^10) := by
  by_contra! hh
  rw [show 10=2*5 by decide,pow_mul] at hp hh
  exact short hp (hc.trans (Nat.le_self_pow (by decide : 2≠0) c)) (Refined.order_ge le_rfl c) hh

theorem tenth_thin (g : ATG.Geometric) (hc : 2≤c)
    (hp : Primitive (a^2) (b^3) (c^10)) : Multiplicity.Thin c := by
  by_contra ht
  rw [show 10=2*5 by decide,pow_mul] at hp
  exact full_fifth g (hc.trans (Nat.le_self_pow (by decide : 2≠0) c))
    (Multiplicity.lift_orders (Multiplicity.thick_of_not_thin ht) (by decide)) hp

end FCBridge.Dense
#print axioms FCBridge.Dense.short
#print axioms FCBridge.Dense.full_fifth
#print axioms FCBridge.Dense.by_five
#print axioms FCBridge.Dense.tenth_large
#print axioms FCBridge.Dense.tenth_thin
