import Results

namespace SFC3.Complete
open SFC3.Lattice

variable {n : ℕ} {R : Fin n → Row} {G : Cubic ℤ} {T : BasisMap ℤ}
  {a b N d m B K Y : ℤ} {l : List (Segment (poly G T m))}

def prior (R : Fin n → Row) (i : Fin n) : ℤ :=
  ∏ j ∈ Finset.univ.filter (fun j => j < i), (R j).m

structure RowChecks (R : Fin n → Row) : Prop where
  pos : ∀ i, 0 < (R i).m
  primitive : ∀ i, Int.gcd (Int.gcd (R i).r (R i).s) (R i).m = 1
  step : ∀ i, Int.gcd (R i).m (prior R i) = 1

theorem RowChecks.good (h : RowChecks R) : Good R := by
  have pair (i j : Fin n) (lt : j < i) : IsCoprime (R i).m (R j).m := by
    have hd : (R j).m ∣ prior R i :=
      Finset.dvd_prod_of_mem (fun j => (R j).m) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (h.step i)).of_isCoprime_of_dvd_right hd
  refine ⟨h.pos,?_,?_⟩
  · intro i
    obtain ⟨u,v,e⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (h.primitive i)
    rw [Int.gcd_eq_gcd_ab] at e
    refine ⟨u*Int.gcdA (R i).r (R i).s,u*Int.gcdB (R i).r (R i).s,v,?_⟩
    linear_combination e
  · intro i j hij
    rcases lt_or_gt_of_ne hij with lt|lt
    · exact (pair j i lt).symm
    · exact pair i j lt

theorem delta_check (G : Cubic ℤ) (d : ℤ) :
    Count.disc (Signs.Coeff.mk G.A (3*G.B) (3*G.C) G.D) = -108*d ↔ G.delta = 4*d := by
  have he : Count.disc (Signs.Coeff.mk G.A (3*G.B) (3*G.C) G.D) = G.disc := by
    simp only [Count.disc,Cubic.disc]; ring
  rw [he,G.disc_formula]
  omega

theorem raw_check (G : Cubic ℤ) (T : BasisMap ℤ) (m : ℤ) :
    (m ∣ pol G T.p T.u T.p T.u ∧ m ∣ 3*pol G T.p T.u T.q T.v ∧
     m ∣ 3*pol G T.q T.v T.p T.u ∧ m ∣ pol G T.q T.v T.q T.v) ↔ Divides m (G.change T) := by
  have e₁ : pol G T.p T.u T.q T.v = (G.change T).B := by
    simp only [Cubic.change,pol]; ring
  have e₂ : pol G T.q T.v T.p T.u = (G.change T).C := by
    simp only [Cubic.change,pol]; ring
  rw [e₁,e₂,diagonal,diagonal]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.a,h.b,h.c,h.d⟩⟩

/-- A direct interface for ordered rows. The equality of the quotient discriminant
    is a consequence, and the scale need not be maximal. -/
theorem verifier_iff (hd : d ≠ 0) (hm : 0 < m)
    (hdisc : Count.disc (Signs.Coeff.mk G.A (3*G.B) (3*G.C) G.D) = -108*d)
    (rows : RowChecks R) (basis : Certificate R T)
    (index : (Int.gcd m 3 : ℤ)*volume R = m)
    (raw : m ∣ pol G T.p T.u T.p T.u ∧ m ∣ 3*pol G T.p T.u T.q T.v ∧
      m ∣ 3*pol G T.q T.v T.p T.u ∧ m ∣ pol G T.q T.v T.q T.v)
    (bounds : Bounds G T d (volume R) (Int.gcd m 3) K B Y)
    (chain : Chain K Y 1 l) :
    (a,b,N) ∈ results G T d m B l ↔ N = d*m^2 ∧ Solution a b d m B ∧
      ∃ z w, InL R z w ∧ Int.gcd z w = 1 ∧ |G.eval z w| = m ∧ G.H z w = -b := by
  rw [← basis.det] at index bounds
  exact results_iff (g := (Int.gcd m 3 : ℤ)) (K := K) (Y := Y)
    ⟨hd,(delta_check G d).mp hdisc,hm,index,(raw_check G T m).mp raw,bounds,chain⟩
    rows.good basis

end SFC3.Complete
