import Fifth

/-! Independent of Gaussian factorization. Directly sieve x²+z⁴=y^n. -/
set_option autoImplicit false
namespace FC.Four
open Bits

def allowed (start m r i : ℕ) : Bool :=
  let b := (Fifth.base start i)^4%m
  decide (m.gcd (b.gcd r)=1) &&
    (List.range m).any fun x => decide ((x^2%m+b)%m=r)

def table (start : ℕ) : List Row :=
  rows Fifth.mods fun m r => periodic 20 m (allowed start m r)

def candidate (start c i : ℕ) : Bool :=
  let b := (Fifth.base start i)^4
  if b=0 ∨ b.gcd c≠1 then true else nonsquare (c-b)

def values : List ℕ := powers 92 7 92

def row (start : ℕ) (t : List Row) (c : ℕ) : Bool :=
  checkBits (candidate start c) (intersect c (full 20) t) 8192

def one (L : List ℕ) (start : ℕ) : Bool :=
  let t := table start
  L.all (row start t)

def scanSum : Bool :=
  (List.range 8).all (one values)

theorem allowed_of_solution {x start i c m : ℕ}
    (hg : ((Fifth.base start i)^4).gcd c=1)
    (he : x^2+(Fifth.base start i)^4=c) (hm : 0<m) :
    allowed start m (c%m) (i%m) = true := by
  have h : Fifth.base start (i%m)%m=Fifth.base start i%m := by
    unfold Fifth.base
    rw [Nat.add_mod,Nat.mul_mod 8,Nat.mod_mod,
      Nat.add_mod start (8*i) m,Nat.mul_mod 8 i m]
  have hx : (Fifth.base start (i%m))^4%m = (Fifth.base start i)^4%m := by
    rw [Nat.pow_mod,h,← Nat.pow_mod]
  simp only [allowed,hx,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨Fifth.gcd_mod hg m,List.any_eq_true.mpr
      ⟨x%m,List.mem_range.mpr (Nat.mod_lt _ hm),decide_eq_true ?_⟩⟩
  rw [← Nat.pow_mod,← Nat.add_mod,he]

theorem row_sound {x start i c : ℕ} (hi : i < 2^20)
    (hp : Primitive (x^2) ((Fifth.base start i)^4) c)
    (he : x^2+(Fifth.base start i)^4=c)
    (h : row start (table start) c = true) : False := by
  have hbit : (intersect c (full 20) (table start)).testBit i=true := by
    apply intersect_keeps (full_keeps hi)
    intro m hm
    have hm' : 0<m := of_decide_eq_true (List.all_eq_true.mp Fifth.positive_moduli m hm)
    exact ⟨hm',periodic_keeps hm' hi (allowed_of_solution hp.2.2.2.2.2.1 he hm')⟩
  have hc := checked_bit h hbit
  simp only [candidate, hp.2.1.ne',hp.2.2.2.2.2.1,ne_eq,not_true_eq_false,
    or_self,ite_false] at hc
  exact not_square hc hp.1 (by omega)

theorem sum_sound (check : scanSum=true) {x z y n : ℕ} (hn : 7 ≤ n)
    (hp : Primitive (x^2) (z^4) (y^n)) (he : x^2+z^4=y^n)
    (h : Box 92 (x^2) (z^4) (y^n)) : False := by
  unfold Box mx at h
  have hz : z < width 92 4 := width_ok (by decide) (by omega)
  have h8 : z < 8*2^20 := hz
  have hy : y^n ∈ values := mem_powers (by decide) hn (Or.inl rfl) hp.2.2.1 (by omega)
  have hs := List.all_eq_true.mp check (z%8) (List.mem_range.mpr (Nat.mod_lt z (by decide)))
  have hi : z/8 < 2^20 := by omega
  have hb : z = Fifth.base (z%8) (z/8) := (Nat.mod_add_div z 8).symm
  rw [hb] at hp he
  exact row_sound hi hp he (List.all_eq_true.mp hs _ hy)

end FC.Four
#print axioms FC.Four.sum_sound
