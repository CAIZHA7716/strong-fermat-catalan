import TraceModels
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! All characters of modulus 16·9·13 with values in F₁₃.
The four residue classes 703,469,209,145 are respectively
(−1,1,1), (5,1,1), (1,2,1), (1,1,2) modulo (16,9,13).
The coordinate tables are checked on every relevant residue. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4700
namespace FC.Thirteen.Red
open CRT Trace

def x₂ (q : ℕ) := ([0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1][q%16]?).getD 0
def x₄ (q : ℕ) := ([0,0,0,3,0,1,0,2,0,2,0,1,0,3,0,0][q%16]?).getD 0
def x₆ (q : ℕ) := ([0,0,1,0,2,5,0,4,3][q%9]?).getD 0
def x₁₂ (q : ℕ) := ([0,0,1,4,2,9,5,11,3,8,10,7,6][q%13]?).getD 0

def combine (q : ℕ) := 703^x₂ q*469^x₄ q*209^x₆ q*145^x₁₂ q

theorem coords : ∀ q : Fin 402, q.val%2≠0 → q.val%3≠0 → q.val%13≠0 →
    combine q.val % 1872=q.val := by
  decide +kernel

theorem repr {q : ℕ} (hq : q.Prime) (h₅ : 5≤q) (h₁₃ : q≠13) (hQ : q≤401) :
    (q:ZMod 1872)=703^x₂ q*469^x₄ q*209^x₆ q*145^x₁₂ q := by
  have hh (m : ℕ) (hm : m≠1) (hne : m≠q) : q%m≠0 := by
    intro h
    exact hne ((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h) |>.resolve_left hm)
  have ht : combine q % 1872=q := coords ⟨q,by omega⟩ (hh 2 (by decide) (by omega))
    (hh 3 (by decide) (by omega)) (hh 13 (by decide) (Ne.symm h₁₃))
  have he := congrArg (fun n : ℕ => (n:ZMod 1872)) ht
  simp only [ZMod.natCast_mod,combine,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  exact he.symm

theorem image_two : ∀ x : ZMod 13, x^2=1 → ∃ i : Fin 2, x=2^(6*i.val) := by
  decide +kernel

theorem image_four : ∀ x : ZMod 13, x^4=1 → ∃ i : Fin 4, x=2^(3*i.val) := by
  decide +kernel

theorem image_six : ∀ x : ZMod 13, x^6=1 → ∃ i : Fin 6, x=2^(2*i.val) := by
  decide +kernel

theorem image_twelve : ∀ x : ZMod 13, x^12=1 → ∃ i : Fin 12, x=2^i.val := by
  decide +kernel

def exponent (i q : ℕ) :=
  6*(i/288)*x₂ q+3*(i/72%4)*x₄ q+2*(i/12%6)*x₆ q+i%12*x₁₂ q

def valChar (i q : ℕ) := 2^exponent i q % 13

def tr (i q : ℕ) : ℤ :=
  let w := valChar i q
  ((w+q*w^11)%13:ℕ)

theorem character_code (χ : DirichletCharacter (ZMod 13) 1872) :
    ∃ i : ℕ, i<576 ∧ ∀ q : ℕ, q.Prime → 5≤q → q≠13 → q≤401 →
      χ (q:ZMod 1872)=((valChar i q : ℕ):ZMod 13) := by
  obtain ⟨e,he⟩ := image_two (χ 703) (by rw [←map_pow,show (703:ZMod 1872)^2=1 by decide,map_one])
  obtain ⟨i,hi⟩ := image_four (χ 469) (by rw [←map_pow,show (469:ZMod 1872)^4=1 by decide,map_one])
  obtain ⟨j,hj⟩ := image_six (χ 209) (by rw [←map_pow,show (209:ZMod 1872)^6=1 by decide,map_one])
  obtain ⟨k,hk⟩ := image_twelve (χ 145)
    (by rw [←map_pow,show (145:ZMod 1872)^12=1 by decide,map_one])
  let n := 288*e.val+72*i.val+12*j.val+k.val
  have h₀ : n/288=e.val := by unfold n;omega
  have h₁ : n/72%4=i.val := by unfold n;omega
  have h₂ : n/12%6=j.val := by unfold n;omega
  have h₃ : n%12=k.val := by unfold n;omega
  refine ⟨n,by unfold n;omega,?_⟩
  intro q hq h₅ h₁₃ hQ
  rw [repr hq h₅ h₁₃ hQ]
  simp only [valChar,exponent,h₀,h₁,h₂,h₃,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    map_mul,map_pow,he,hi,hj,hk,pow_add,←pow_mul]

theorem inv_char : ∀ x : ZMod 13, x^11=x⁻¹ := by decide +kernel

theorem trace_formula (i q : ℕ) :
    ((tr i q:ℤ):ZMod 13)=(valChar i q:ZMod 13)+(q:ZMod 13)*(valChar i q:ZMod 13)⁻¹ := by
  simp only [tr,Int.cast_natCast,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,inv_char]

def RedMatches (a : ℕ) (b c : ℤ) : Prop :=
  ∃ χ : DirichletCharacter (ZMod 13) 1872,
    ∀ (q : ℕ) [Fact q.Prime], 5≤q → q≠13 → q≤401 → res c q≠0 →
    ((frey a b).trace q:ZMod 13) =
      χ (q:ZMod 1872)+(q:ZMod 13)*(χ (q:ZMod 1872))⁻¹

def Match (a : ℕ) (b c : ℤ) (i : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → 5≤q → q≠13 → q≤401 → res c q≠0 →
    res (freyTrace q (a%q) (res b q)) 13=res (tr i q) 13

theorem RedMatches.code {a : ℕ} {b c : ℤ} (h : RedMatches a b c) :
    ∃ i : ℕ, i<576 ∧ Match a b c i := by
  obtain ⟨χ,hχ⟩ := h
  obtain ⟨i,hi,h⟩ := character_code χ
  refine ⟨i,hi,?_⟩
  intro q hq h₅ h₁₃ hQ hc
  let hqinst : Fact q.Prime := ⟨hq⟩
  let h13inst : Fact (Nat.Prime 13) := ⟨by decide⟩
  have he := hχ q h₅ h₁₃ hQ hc
  rw [h q hq h₅ h₁₃ hQ,←trace_formula] at he
  rw [frey_exact h₅,res_val,res_val,he]

end FC.Thirteen.Red
#print axioms FC.Thirteen.Red.RedMatches.code
