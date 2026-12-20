import Integral
import LocalRows

namespace SFC3.Lattice
open SFC3.Lift

/-- The local root and the associated primitive row, in either chart. -/
def Fits (G : Cubic ℤ) (p e : ℕ) (R : Row) : Prop :=
  R.m = modulus p e ∧
  ((R.s = -1 ∧ (p:ℤ)^e ∣ G.eval 1 R.r) ∨
   (R.r = 1 ∧ (p:ℤ)^e ∣ G.eval (-R.s) 1))

theorem fits_of_vector {G : Cubic ℤ} {p e : ℕ} {x y : ℤ}
    (hp : p.Prime) (he : 1 ≤ e) (h3 : p = 3 → 2 ≤ e)
    (hf : (p:ℤ)^e ∣ G.eval x y) (hh : ¬ (p:ℤ) ∣ G.H x y) :
    ∃ R : Row, Fits G p e R ∧ R.holds x y := by
  rcases local_rows hp he h3 hf hh with ⟨r,h,hr⟩|⟨_,h,hr⟩
  · obtain ⟨v,hv⟩ := h.inverse
    obtain ⟨_,hf',hd⟩ := hr v hv
    exact ⟨⟨run G p r v (depth p e-1),-1,modulus p e⟩,⟨rfl,Or.inl ⟨rfl,hf'⟩⟩,hd⟩
  · obtain ⟨v,hv⟩ := h.inverse
    obtain ⟨_,hf',hd⟩ := hr v hv
    refine ⟨⟨1,-run (swap G) p 0 v (depth p e-1),modulus p e⟩,⟨rfl,Or.inr ⟨rfl,?_⟩⟩,hd⟩
    simpa only [neg_neg] using hf'

theorem Fits.coeffs {G : Cubic ℤ} {p e : ℕ} {R : Row} {P : BasisMap ℤ}
    (h : Fits G p e R) (he : 1 ≤ e) (h3 : p = 3 → 2 ≤ e)
    (hu : R.holds P.p P.u) (hv : R.holds P.q P.v) :
    Divides ((p:ℤ)^e) (G.change P) := by
  obtain ⟨hk,eq,hm⟩ := depth_spec he h3
  have hp : (p:ℤ) ∣ R.m := by rw [h.1,hm]; exact dvd_pow_self _ (by omega)
  have heq : (p:ℤ)^e = g p * R.m := by rw [h.1,hm,eq]
  rw [heq]
  unfold Row.holds at hu hv
  rcases h.2 with ⟨hs,hf⟩ | ⟨hr,hf⟩
  · rw [heq] at hf
    rw [hs,neg_one_mul,← sub_eq_add_neg] at hu hv
    exact affine_divides hp hf (dvd_sub_comm.mp hu) (dvd_sub_comm.mp hv)
  · rw [heq] at hf
    rw [hr,one_mul] at hu hv
    exact swapped_divides hp hf (by simpa only [neg_mul,sub_neg_eq_add] using hu)
      (by simpa only [neg_mul,sub_neg_eq_add] using hv)

structure Factors {ι : Type*} (p e : ι → ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  pos : ∀ i, 1 ≤ e i
  three : ∀ i, p i = 3 → 2 ≤ e i

variable {ι : Type*} {p e : ι → ℕ} {R : ι → Row} {G : Cubic ℤ} {P : BasisMap ℤ}
  {x y : ℤ}

theorem Factors.pair (h : Factors p e) (k : ι → ℕ) :
    Pairwise (fun i j => IsCoprime ((p i:ℤ)^k i) ((p j:ℤ)^k j)) := by
  intro i j hij
  have hc := (Nat.coprime_primes (h.prime i) (h.prime j)).mpr (h.inj.ne hij)
  exact hc.isCoprime.pow_left.pow_right

theorem Factors.good (h : Factors p e) (f : ∀ i, Fits G (p i) (e i) (R i)) : Good R := by
  have mod (i) : (R i).m = (p i:ℤ)^depth (p i) (e i) :=
    (f i).1.trans (depth_spec (h.pos i) (h.three i)).2.2
  constructor
  · intro i
    rw [mod]
    exact pow_pos (by exact_mod_cast (h.prime i).pos) _
  · intro i
    apply Row.primitive_unit
    rcases (f i).2 with he|he
    · exact Or.inr (Or.inr (Or.inr he.1))
    · exact Or.inl he.1
  · intro i j hij
    rw [mod,mod]
    exact h.pair (fun i => depth (p i) (e i)) hij

variable [Fintype ι]

def target (p e : ι → ℕ) := ∏ i, (p i:ℤ)^e i

theorem Factors.target_pos (h : Factors p e) : 0 < target p e :=
  Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast (h.prime i).pos) _)

theorem Factors.volume_eq (h : Factors p e) (f : ∀ i, Fits G (p i) (e i) (R i)) :
    (∏ i, g (p i)) * volume R = target p e := by
  unfold volume target
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨_,eq,hm⟩ := depth_spec (h.pos i) (h.three i)
  rw [(f i).1,hm,eq]

theorem Factors.coeffs (h : Factors p e) (f : ∀ i, Fits G (p i) (e i) (R i))
    (hc : Columns R P) : Divides (target p e) (G.change P) := by
  have d (i) := (f i).coeffs (h.pos i) (h.three i) (P := P) (hc.left i) (hc.right i)
  exact ⟨Fintype.prod_dvd_of_coprime (h.pair e) (fun i => (d i).a),
    Fintype.prod_dvd_of_coprime (h.pair e) (fun i => (d i).b),
    Fintype.prod_dvd_of_coprime (h.pair e) (fun i => (d i).c),
    Fintype.prod_dvd_of_coprime (h.pair e) (fun i => (d i).d)⟩

theorem Factors.rows (h : Factors p e) (hf : target p e ∣ G.eval x y)
    (hh : ∀ i, ¬ (p i:ℤ) ∣ G.H x y) :
    ∃ R : ι → Row, (∀ i, Fits G (p i) (e i) (R i)) ∧ InL R x y := by
  have ex (i) : ∃ r, Fits G (p i) (e i) r ∧ r.holds x y := by
    have hd : (p i:ℤ)^e i ∣ target p e :=
      Finset.dvd_prod_of_mem (fun j => (p j:ℤ)^e j) (Finset.mem_univ i)
    exact fits_of_vector (h.prime i) (h.pos i) (h.three i) (hd.trans hf) (hh i)
  exact ⟨fun i => (ex i).choose,fun i => (ex i).choose_spec.1,fun i => (ex i).choose_spec.2⟩

theorem Factors.correction (h : Factors p e) :
    (∏ i, g (p i)) = (Int.gcd (target p e) 3 : ℤ) := by
  classical
  by_cases he : ∃ i, p i = 3
  · obtain ⟨i,hi⟩ := he
    have hd : (p i:ℤ)^e i ∣ target p e :=
      Finset.dvd_prod_of_mem (fun j => (p j:ℤ)^e j) (Finset.mem_univ i)
    have h3 : ((3:ℕ):ℤ) ∣ target p e := by
      rw [← hi]
      exact (dvd_pow_self _ (show 0 < e i from h.pos i).ne').trans hd
    have hg : Int.gcd (target p e) 3 = 3 := Nat.gcd_eq_right (Int.ofNat_dvd_left.mp h3)
    rw [hg,Finset.prod_eq_single i]
    · simp [g,hi]
    · intro j _ hj
      have ne : p j ≠ 3 := fun he => hj (h.inj (he.trans hi.symm))
      simp [g,ne]
    · simp
  · have ne (i) : p i ≠ 3 := fun hi => he ⟨i,hi⟩
    have hc : IsCoprime (target p e) 3 := by
      apply IsCoprime.prod_left
      intro i _
      have hi := ((Nat.coprime_primes (h.prime i) Nat.prime_three).mpr (ne i)).isCoprime
      norm_num at hi
      exact hi.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one.mp hc]
    simp [g,ne]

end SFC3.Lattice
