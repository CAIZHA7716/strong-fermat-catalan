import Results
import Candidates

namespace SFC3.Complete
open SFC3.Lattice

variable {ι : Type*} [Fintype ι] {p e : ι → ℕ} {R : ι → Row}
  {G : Cubic ℤ} {d m B a b z w : ℤ}

/-- The part still to be supplied for a branch chosen by local lifting. -/
structure Packet (G : Cubic ℤ) (R : ι → Row) (d m B : ℤ) where
  T : BasisMap ℤ
  K : ℤ
  Y : ℤ
  bands : List (Segment (poly G T m))
  basis : Certificate R T
  bounds : Bounds G T d |T.det| (Int.gcd m 3) K B Y
  chain : Chain K Y 1 bands

def Packet.out (c : Packet G R d m B) := results G c.T d m B c.bands

theorem Packet.checked (c : Packet G R d m B) (hd : d ≠ 0) (hδ : G.delta = 4*d)
    (h : Factors p e) (hm : target p e = m) (f : ∀ i, Fits G (p i) (e i) (R i)) :
    Checked G c.T d m (Int.gcd m 3) c.K B c.Y c.bands := by
  subst m
  exact ⟨hd,hδ,h.target_pos,h.determinant f c.basis,h.coeffs f c.basis.toColumns,
    c.bounds,c.chain⟩

theorem Solution.coprime (s : Solution a b d m B) : Int.gcd b m = 1 := by
  have ht : m ∣ d*m^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  exact Int.isCoprime_iff_gcd_eq_one.mp
    ((Int.isCoprime_iff_gcd_eq_one.mpr s.cop).of_isCoprime_of_dvd_right ht)

theorem Solution.units (s : Solution a b d m B) (h : Factors p e) (hm : target p e = m)
    (hh : G.H z w = -b) (i : ι) : ¬ (p i:ℤ) ∣ G.H z w := by
  rw [hh,dvd_neg]
  have hpm : (p i:ℤ) ∣ m := by
    rw [← hm]
    exact (dvd_pow_self _ (show 0 < e i from h.pos i).ne').trans
      (Finset.dvd_prod_of_mem (fun j => (p j:ℤ)^e j) (Finset.mem_univ i))
  intro hp
  obtain ⟨u,v,he⟩ := Int.isCoprime_iff_gcd_eq_one.mpr s.coprime
  have ho : (p i:ℤ) ∣ 1 := he ▸ dvd_add (hp.mul_left u) (hpm.mul_left v)
  have h1 := Int.le_of_dvd (by decide : (0:ℤ) < 1) ho
  have h2 := (h.prime i).two_le
  omega

/-- This branch is selected before any basis or witnesses are supplied. -/
def Branch (G : Cubic ℤ) (p e : ι → ℕ) (R : ι → Row) (a b d m B : ℤ) : Prop :=
  (∀ i, Fits G (p i) (e i) (R i)) ∧ Good R ∧
  (∃ z w, InL R z w ∧ Int.gcd z w = 1 ∧ G.eval z w = m ∧ G.H z w = -b) ∧
  ∀ c : Packet G R d m B, (a,b,d*m^2) ∈ c.out

theorem pick_branch (h : Factors p e) (hm : target p e = m) (hd : d ≠ 0)
    (s : Solution a b d m B) (rep : Representative a b d m G) :
    ∃ R : ι → Row, Branch G p e R a b d m B := by
  obtain ⟨z,w,hc,hf,hh⟩ := rep.target
  have hp : 0 < m := hm ▸ h.target_pos
  obtain ⟨R,f,hz⟩ := h.rows (show target p e ∣ G.eval z w by rw [hf,hm]) (s.units h hm hh)
  refine ⟨R,f,h.good f,⟨z,w,hz,hc,hf,hh⟩,?_⟩
  intro c
  exact (results_iff (c.checked hd rep.delta h hm f) (h.good f) c.basis).mpr
    ⟨rfl,s,z,w,hz,hc,by rw [hf,abs_of_pos hp],hh⟩

theorem from_solution (h : Factors p e) (hm : target p e = m) (hd : d ≠ 0)
    (s : Solution a b d m B) :
    ∃ G : Cubic ℤ, Candidate d G ∧ Representative a b d m G ∧
      ∃ R : ι → Row, Branch G p e R a b d m B := by
  obtain ⟨G,rep⟩ := integer_representative (hm ▸ h.target_pos) hd s.eq s.coprime
  exact ⟨G,rep.candidate,rep,pick_branch h hm hd s rep⟩

end SFC3.Complete
