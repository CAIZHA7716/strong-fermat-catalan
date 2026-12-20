import DirectionalRows
import UnitCase
import MordellTail

/-!
Assemble the signed twelve-full theorem from the two parts still
requiring separate certification. The spectral argument is used only
through Height12. Packets12 specifies an existence and an empty list
for each retained finite direction. No unproved constant is introduced.
-/
set_option autoImplicit false
namespace SFC12
open SFC3 SFC3.Kernel SFC3.Lattice SFC3.Complete

/-- Entries (k,b0) give |N| < 2^k and |b| < 2^b0.
The second coordinate uses ceil(ceil(h / log 2) / 3) in the article. -/
def cutoffOf (v w : ℕ) : ℕ × ℕ :=
  let pick := fun (a b c d : ℕ × ℕ) =>
    if w = 0 then a else if w = 13 then c else if w = 14 then d else b
  if v = 0 then pick (222,87) (166,63) (181,70) (172,66)
  else if v % 2 = 0 then pick (157,58) (125,45) (131,48) (128,46)
  else if v = 13 then pick (198,76) (149,56) (160,62) (154,59)
  else if v = 15 then pick (187,72) (141,53) (152,58) (147,55)
  else if v = 17 then pick (178,68) (138,51) (146,55) (141,53)
  else if v = 19 then pick (171,64) (132,49) (140,52) (138,51)
  else pick (164,61) (131,48) (135,50) (132,49)

theorem cutoff_max (v w : ℕ) : (cutoffOf v w).1 ≤ 222 ∧ (cutoffOf v w).2 ≤ 87 := by
  unfold cutoffOf
  dsimp only
  split_ifs <;> decide

def cell (N : ℤ) := cutoffOf (N.natAbs.factorization 2) (N.natAbs.factorization 3)
def Cap (N : ℤ) : ℕ := 2 ^ (cell N).1
def Box (N : ℤ) : ℤ := 2 ^ (cell N).2

/-- Only solutions with |N| > 1 need height bounds. -/
def Height12 : Prop :=
  ∀ a b N : ℤ, 0 < a → b ≠ 0 → 1 < N.natAbs → Int.gcd b N = 1 →
    a^2+b^3 = N → Full12 N → N.natAbs < Cap N ∧ |b| < Box N

/-- A packet certifies its lattice basis, inequalities and the chain of
intervals. Its output is computed by the verified recovery routine. -/
def Packets12 : Prop :=
  ∀ N : ℤ, 1 < N.natAbs → N.natAbs < Cap N →
    ∀ (D : ℤ) (d u m : ℕ), Decomposition N D d u m → Allowed D →
      ∀ G, Candidate D G → HasValue G m 2 → HasValue G m 9 →
        ∀ t : Directions m, (∀ i, Active G (primes m i) (t i)) →
          ∃ c : Packet G (rows G m t) D m (Box N), c.out = []

theorem cap_upper (N : ℤ) : Cap N ≤ 2^222 :=
  Nat.pow_le_pow_right (by decide) (cutoff_max _ _).1

theorem finite_inputs : {N : ℤ | N.natAbs < Cap N}.Finite := by
  apply (Set.finite_Icc (-(2^222) : ℤ) (2^222)).subset
  intro N h
  have he : N.natAbs < 2^222 := lt_of_lt_of_le h (cap_upper N)
  constructor <;> omega

/-- Each selected direction admits a certified finite output, and any
solution would have to occur in that output. -/
theorem exclude_nonunit (pack : Packets12) {a b N : ℤ}
    (ha : 0 < a) (hb : b ≠ 0) (hn : 1 < N.natAbs) (hc : Int.gcd b N = 1)
    (eq : a^2+b^3 = N) (hf : Full12 N) (hnc : N.natAbs < Cap N) (hu : |b| < Box N) :
    False := by
  obtain ⟨D,d,u,m,h⟩ := decompose (by omega : N ≠ 0) hf
  have hd : Allowed D := ⟨h.nonzero,h.bound (hnc.trans_le (cap_upper N)),
    h.abs_eq.symm ▸ h.split.sqfree⟩
  have s : Solution a b D m (Box N) := ⟨ha,hb,hu,by rw [h.eq]; exact hc,eq.trans h.eq.symm⟩
  have hm : 0 < (m:ℤ) := by exact_mod_cast h.m_pos
  obtain ⟨G,rep⟩ := integer_representative hm h.nonzero s.eq s.coprime
  obtain ⟨z,w,hzw,hf',hh⟩ := rep.target
  have fac := support_factors (sixfold h)
  have tar := support_target h.m_pos
  obtain ⟨t,ht,fit,inside⟩ := select_rows fac hf' h.m_pos (s.units fac tar hh)
  obtain ⟨c,hc'⟩ := pack N hn hnc D d u m h hd G rep.candidate
    (has_value (by decide) hf') (has_value (by decide) hf') t ht
  have mem : (a,b,N) ∈ c.out :=
    (results_iff (c.checked h.nonzero rep.delta fac tar fit) (fac.good fit) c.basis).mpr
      ⟨h.eq.symm,s,z,w,inside,hzw,by rw [hf',abs_of_pos hm],hh⟩
  rw [hc'] at mem
  exact List.not_mem_nil mem

theorem tail_of_checks (height : Height12) (pack : Packets12) : SFC3.Route.Tail := by
  intro a b N ha hb hn hc eq hf
  by_cases h : 1 < N.natAbs
  · obtain ⟨hnc,hu⟩ := height a b N ha hb h hc eq hf
    exact (exclude_nonunit pack ha hb h hc eq hf hnc hu).elim
  · exact UnitCase.unit_case ha hb (by omega) eq

theorem mordell_of_checks (height : Height12) (pack : Packets12) : MordellStatement :=
  mordell_of_tail (tail_of_checks height pack)

end SFC12
#print SFC12.Height12
#print SFC12.Packets12
#check SFC12.tail_of_checks
#check SFC12.mordell_of_checks
#print axioms SFC12.cutoff_max
#print axioms SFC12.finite_inputs
#print axioms SFC12.exclude_nonunit
#print axioms SFC12.tail_of_checks
#print axioms SFC12.mordell_of_checks
