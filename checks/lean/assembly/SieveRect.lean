import SievePlane
import SieveGrid

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace SFC5.Sieve
open Bits

def ex0 : ℕ := ticks 1568 3137 3074 ||| ticks 1568 9407 393
def ex1 : ℕ := bit 547

variable {j : Bool} {l : List (ℕ × ℕ)} {X H : ℕ} {x y : ℤ}

def primeRows (j : Bool) (l : List (ℕ × ℕ)) :=
  ∀ w∈l, w.1.Prime ∧ 7 ≤ w.1 ∧ w.1 ≤ Joint.stop j

theorem hit (hp : primeRows j l)
    (hm : ∀ w∈l, check j w.1 w.2=true)
    (hl : ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ Joint.stop j → Joint.Loc j x y p)
    (hx : |x| ≤ (X:ℤ)) (hy : |y| < (H:ℤ)) :
    ∃ i n : ℕ, i<width X ∧ n<H ∧
      (((i:ℤ)=x+X ∧ (n:ℤ)=y) ∨ ((i:ℤ)= -x+X ∧ (n:ℤ)= -y)) ∧
      (region X H l).testBit (i+width X*n)=true := by
  rw [abs_le] at hx
  rw [abs_lt] at hy
  have hh : ∃ i n : ℕ, i<width X ∧ n<H ∧
      (((i:ℤ)=x+X ∧ (n:ℤ)=y) ∨ ((i:ℤ)= -x+X ∧ (n:ℤ)= -y)) := by
    unfold width
    by_cases h : 0≤y
    · exact ⟨(x+X).toNat,y.toNat,by omega,by omega,Or.inl ⟨by omega,by omega⟩⟩
    · exact ⟨(-x+X).toNat,(-y).toNat,by omega,by omega,Or.inr ⟨by omega,by omega⟩⟩
  obtain ⟨i,n,hi,hn,he⟩ := hh
  refine ⟨i,n,hi,hn,he,keep hi hn ?_⟩
  rintro ⟨p,m⟩ hw
  obtain ⟨h1,h2,h3⟩ := hp (p,m) hw
  have : Fact (Nat.Prime p) := ⟨h1⟩
  have ht : good m (x:ZMod p) (y:ZMod p) := from_loc h2 (hm (p,m) hw) (hl p h1 h2 h3)
  refine ⟨Nat.Prime.pos h1,?_⟩
  rcases he with ⟨h4,h5⟩|⟨h4,h5⟩
  · have hi' := congrArg (fun z : ℤ => (z:ZMod p)) h4
    have hn' := congrArg (fun z : ℤ => (z:ZMod p)) h5
    push_cast at hi' hn'
    exact row_hit hi' hn' ht
  · have hi' := congrArg (fun z : ℤ => (z:ZMod p)) h4
    have hn' := congrArg (fun z : ℤ => (z:ZMod p)) h5
    push_cast at hi' hn'
    exact row_hit hi' hn' (good_neg ht)

theorem rectangle0 (hp : primeRows false l)
    (hm : ∀ w∈l, check false w.1 w.2=true) (hc : region 1568 3074 l=ex0)
    (hb : smallBox false x y)
    (hl : ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ Joint.stop false → Joint.Loc false x y p) :
    Joint.special false x y := by
  change |x| ≤ 1568 ∧ |y| ≤ 3073 at hb
  obtain ⟨i,n,hi,hn,he,hr⟩ := hit (X:=1568) (H:=3074) hp hm hl hb.1 (by omega)
  rw [hc,ex0,Nat.testBit_or,Bool.or_eq_true] at hr
  change i<3137 at hi
  change x=0 ∨ 3*x+4*y=0
  rcases hr with h|h
  · obtain ⟨q,hq,hq'⟩ := ticks_hit h
    change i+3137*n=1568+3137*q at hq'
    left;omega
  · obtain ⟨q,hq,hq'⟩ := ticks_hit h
    change i+3137*n=1568+9407*q at hq'
    have hh : n=3*q := by omega
    right;omega

theorem rectangle1 (hp : primeRows true l)
    (hm : ∀ w∈l, check true w.1 w.2=true) (hc : region 547 1668 l=ex1)
    (hb : smallBox true x y)
    (hl : ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ Joint.stop true → Joint.Loc true x y p) :
    Joint.special true x y := by
  change |x| ≤ 547 ∧ |y| ≤ 1667 at hb
  obtain ⟨i,n,hi,hn,he,hr⟩ := hit (X:=547) (H:=1668) hp hm hl hb.1 (by omega)
  rw [hc,ex1,bit_iff] at hr
  change i<1095 at hi
  change 547=i+1095*n at hr
  change x=0 ∧ y=0
  omega

end SFC5.Sieve
#print axioms SFC5.Sieve.rectangle0
#print axioms SFC5.Sieve.rectangle1
