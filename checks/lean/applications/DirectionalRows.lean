import FullBranch

/-!
The finitely many local directions needed in the twelve-full computation.
The label none stands for the direction (0:1). The inverse in the lifting
recursion is fixed by the extended Euclidean algorithm.
-/
set_option autoImplicit false

namespace SFC12
open SFC3 SFC3.Lift SFC3.Lattice SFC3.Complete

variable {G : Cubic ℤ} {p e m : ℕ} {x y t : ℤ}

def Active (G : Cubic ℤ) (p : ℕ) : Option (Fin p) → Prop
  | some t => Initial G p t.val
  | none => Initial (swap G) p 0

def liftAt (G : Cubic ℤ) (p e : ℕ) (t : ℤ) : ℤ :=
  run G p t (Int.gcdA (slope G p t) p) (depth p e - 1)

def selected (G : Cubic ℤ) (p e : ℕ) : Option (Fin p) → Row
  | some t => ⟨liftAt G p e t.val, -1, modulus p e⟩
  | none => ⟨1, -liftAt (swap G) p e 0, modulus p e⟩

theorem canonical_inverse (hp : p.Prime) (h : Initial G p t) :
    Inverse p (slope G p t) (Int.gcdA (slope G p t) p) := by
  have hc := Int.isCoprime_iff_gcd_eq_one.mp (cop hp (h.unitSlope hp)).symm
  refine ⟨Int.gcdB (slope G p t) p, ?_⟩
  rw [← Int.gcd_eq_gcd_ab, hc, Nat.cast_one]

theorem select_of_vector (hp : p.Prime) (he : 1 ≤ e) (h3 : p = 3 → 2 ≤ e)
    (hf : (p:ℤ)^e ∣ G.eval x y) (hh : ¬ (p:ℤ) ∣ G.H x y) :
    ∃ t : Option (Fin p), Active G p t ∧ Fits G p e (selected G p e t) ∧
      (selected G p e t).holds x y := by
  rcases local_rows hp he h3 hf hh with ⟨r,h,hr⟩|⟨_,h,hr⟩
  · have hr₀ := h.residue
    let f : Fin p := ⟨r.toNat, by omega⟩
    have hr' : (f.val : ℤ) = r := by dsimp [f]; omega
    obtain ⟨_,hf',hd⟩ := hr _ (canonical_inverse hp h.initial)
    refine ⟨some f, ?_⟩
    rw [Active,selected,hr']
    exact ⟨h.initial,⟨rfl,Or.inl ⟨rfl,hf'⟩⟩,hd⟩
  · obtain ⟨_,hf',hd⟩ := hr _ (canonical_inverse hp h.initial)
    refine ⟨none,h.initial,⟨rfl,Or.inr ⟨rfl,?_⟩⟩,hd⟩
    simpa only [selected, liftAt, neg_neg] using hf'

abbrev Directions (m : ℕ) := (i : Support m) → Option (Fin (primes m i))

def rows (G : Cubic ℤ) (m : ℕ) (t : Directions m) (i : Support m) : Row :=
  selected G (primes m i) (orders m i) (t i)

theorem select_rows (h : Factors (primes m) (orders m)) (hf : G.eval x y = (m:ℤ))
    (hm : 0 < m) (hh : ∀ i, ¬ (primes m i:ℤ) ∣ G.H x y) :
    ∃ t : Directions m, (∀ i, Active G (primes m i) (t i)) ∧
      (∀ i, Fits G (primes m i) (orders m i) (rows G m t i)) ∧ InL (rows G m t) x y := by
  have hdir (i : Support m) :
      ∃ t, Active G (primes m i) t ∧
        Fits G (primes m i) (orders m i) (selected G (primes m i) (orders m i) t) ∧
        (selected G (primes m i) (orders m i) t).holds x y := by
    apply select_of_vector (h.prime i) (h.pos i) (h.three i) _ (hh i)
    rw [hf,← support_target hm]
    exact Finset.dvd_prod_of_mem (fun j => (primes m j:ℤ)^orders m j) (Finset.mem_univ i)
  exact ⟨fun i => (hdir i).choose, fun i => (hdir i).choose_spec.1,
    fun i => (hdir i).choose_spec.2.1,fun i => (hdir i).choose_spec.2.2⟩

def HasValue (G : Cubic ℤ) (m q : ℕ) : Prop :=
  ∃ i j : Fin q, G.eval i.val j.val ≡ (m:ℤ) [ZMOD (q:ℤ)]

theorem has_value {q : ℕ} (hq : 0 < q) (hf : G.eval x y = (m:ℤ)) :
    HasValue G m q := by
  have hq' : 0 < (q:ℤ) := by omega
  have red (z : ℤ) : ∃ i : Fin q, (i.val:ℤ) ≡ z [ZMOD (q:ℤ)] := by
    have hlo := Int.emod_nonneg z hq'.ne'
    have hhi := Int.emod_lt_of_pos z hq'
    refine ⟨⟨(z % q).toNat,by omega⟩,?_⟩
    change (↑(z % (q:ℤ)).toNat:ℤ) % q = z % q
    rw [Int.toNat_of_nonneg hlo, Int.emod_emod]
  obtain ⟨i, hi⟩ := red x
  obtain ⟨j, hj⟩ := red y
  refine ⟨i,j,?_⟩
  rw [← hf]
  unfold Cubic.eval
  exact ((((Int.ModEq.refl _).mul (hi.pow 3)).add
    (((Int.ModEq.refl _).mul (hi.pow 2)).mul hj)).add
    (((Int.ModEq.refl _).mul hi).mul (hj.pow 2))).add ((Int.ModEq.refl _).mul (hj.pow 3))

theorem finite_directions (m : ℕ) : Finite (Directions m) := by infer_instance

end SFC12
#check SFC12.select_rows
#print axioms SFC12.select_rows
#print axioms SFC12.has_value
#print axioms SFC12.finite_directions
