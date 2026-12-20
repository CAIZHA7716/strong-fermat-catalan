import DyadicTwelve
import TwelveAssembly
import SieveDone

/-!
The local and archimedean comparisons with their rounded costs are
the input here. The implications from them to BOTH integer bounds
are verified for every cell. See audit/dyadic.py for the cost computations.
-/
set_option autoImplicit false
namespace SFC12
open Real SFC12.Dyadic

def entry0 : Plan := ⟨179,635010,2214093,[(28,2875683),(37,2235894)]⟩
def entry1 : Plan := ⟨131,462975,1891007,[(15,2511309),(23,1983284),(24,1897390)]⟩
def entry2 : Plan := ⟨145,512144,1867868,[(20,2511309),(28,1921346),(29,1871520)]⟩
def entry3 : Plan := ⟨137,488227,1880180,[(17,2511309),(25,1954508),(26,1885292)]⟩
def entry4 : Plan := ⟨119,409353,2223154,[(9,2766324),(14,2370356),(16,2255109)]⟩
def entry5 : Plan := ⟨92,325999,2005982,[(4,2401950),(7,2195492),(8,2070595),(9,2036717)]⟩
def entry6 : Plan := ⟨98,331124,1930023,[(6,2401950),(10,2107961),(11,1978113),(12,1952867)]⟩
def entry7 : Plan := ⟨95,337105,1978113,[(5,2401950),(9,2149312),(10,2005982)]⟩
def entry8 : Plan := ⟨158,557960,2116705,[(22,2766324),(30,2159534),(31,2119620)]⟩
def entry9 : Plan := ⟨116,410273,1821877,[(11,2401950),(18,1952867),(19,1832891)]⟩
def entry10 : Plan := ⟨127,444794,1781648,[(15,2401950),(23,1873925),(24,1788032)]⟩
def entry11 : Plan := ⟨121,428754,1803115,[(13,2401950),(20,1909376),(21,1811987)]⟩
def entry12 : Plan := ⟨148,526380,2130623,[(18,2766324),(26,2197265),(27,2135195)]⟩
def entry13 : Plan := ⟨109,386502,1845149,[(9,2401950),(15,2005982),(16,1873925),(17,1858780)]⟩
def entry14 : Plan := ⟨119,419664,1803115,[(12,2401950),(19,1930023),(20,1821877),(21,1811987)]⟩
def entry15 : Plan := ⟨114,401183,1821877,[(11,2401950),(17,1952867),(18,1845149),(19,1832891)]⟩
def entry16 : Plan := ⟨140,496042,2146022,[(15,2766324),(23,2238299),(24,2152406)]⟩
def entry17 : Plan := ⟨105,367329,1873925,[(8,2401950),(13,2036717),(15,1909376)]⟩
def entry18 : Plan := ⟨113,401587,1832891,[(11,2401950),(17,1952867),(18,1845149)]⟩
def entry19 : Plan := ⟨109,377412,1845149,[(9,2401950),(15,2005982),(16,1873925),(17,1858780)]⟩
def entry20 : Plan := ⟨133,470912,2167489,[(13,2766324),(20,2273750),(21,2176361)]⟩
def entry21 : Plan := ⟨100,353698,1909376,[(6,2401950),(10,2107961),(12,1978113),(13,1930023)]⟩
def entry22 : Plan := ⟨107,380007,1858780,[(9,2401950),(14,2005982),(16,1890736)]⟩
def entry23 : Plan := ⟨105,358239,1873925,[(8,2401950),(13,2036717),(15,1909376)]⟩
def entry24 : Plan := ⟨126,443341,2186250,[(11,2766324),(17,2317241),(19,2209523)]⟩
def entry25 : Plan := ⟨98,327402,1930023,[(6,2401950),(10,2107961),(11,1978113),(12,1952867)]⟩
def entry26 : Plan := ⟨102,363477,1890736,[(7,2401950),(12,2070595),(13,1930023),(14,1909376)]⟩
def entry27 : Plan := ⟨100,344608,1909376,[(6,2401950),(10,2107961),(12,1978113),(13,1930023)]⟩

def planOf (v w : ℕ) : Plan :=
  let pick := fun (a b c d : Plan) =>
    if w = 0 then a else if w = 13 then c else if w = 14 then d else b
  if v = 0 then pick entry0 entry1 entry2 entry3
  else if v % 2 = 0 then pick entry4 entry5 entry6 entry7
  else if v = 13 then pick entry8 entry9 entry10 entry11
  else if v = 15 then pick entry12 entry13 entry14 entry15
  else if v = 17 then pick entry16 entry17 entry18 entry19
  else if v = 19 then pick entry20 entry21 entry22 entry23
  else pick entry24 entry25 entry26 entry27

set_option maxHeartbeats 800000 in
theorem plans (v w : ℕ) : valid (planOf v w) (cutoffOf v w) = true := by
  unfold planOf cutoffOf
  dsimp only
  split_ifs <;> decide +kernel

def total (a b N : ℤ) : ℕ := max (a.natAbs^2) (max (b.natAbs^3) N.natAbs)

def schedule (N : ℤ) := planOf (N.natAbs.factorization 2) (N.natAbs.factorization 3)

/-- Explicit finite selection of the two spectral inequalities.
They are assumptions, including the costs from the local slots and metrics. -/
def Costs12 : Prop :=
  ∀ a b N : ℤ, 0 < a → b ≠ 0 → 1 < N.natAbs → Int.gcd b N = 1 →
    a^2+b^3 = N → SFC3.Route.Full12 N →
    let p := schedule N
    estimates (log (total a b N)) (log N.natAbs) p.square p.last 0 p.steps

theorem below_pow {n k : ℕ} (hn : 0 < n) (hl : log n < k*log 2) : n < 2^k := by
  rw [← Real.log_pow] at hl
  have hh := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hl
  exact_mod_cast hh

theorem height_of_costs (est : Costs12) : Height12 := by
  intro a b N ha hb hn hc he hf
  have hN : 0 < N.natAbs := by omega
  have hb' := Int.natAbs_pos.mpr hb
  have hx : N.natAbs ≤ total a b N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hy : b.natAbs^3 ≤ total a b N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hle : log N.natAbs ≤ log (total a b N) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hx)
  have hv : valid (schedule N) ((cell N).1,(cell N).2) = true := plans _ _
  obtain ⟨_,hyN,hbB⟩ := bounds _ hv hle (est a b N ha hb hn hc he hf)
  refine ⟨below_pow hN hyN,?_⟩
  have hl : log ((b.natAbs:ℝ)^3) < 3 * ((cell N).2:ℝ)*log 2 :=
    lt_of_le_of_lt (Real.log_le_log (by positivity) (by exact_mod_cast hy)) hbB
  rw [Real.log_pow] at hl
  rw [Nat.cast_ofNat] at hl
  have hp : b.natAbs < 2^(cell N).2 := below_pow hb' (by linarith only [hl])
  unfold Box
  rw [← Int.natCast_natAbs]
  exact_mod_cast hp

theorem tail_of_costs (est : Costs12) (pack : Packets12) : SFC3.Route.Tail :=
  tail_of_checks (height_of_costs est) pack

theorem mordell_of_costs (est : Costs12) (pack : Packets12) : MordellStatement :=
  mordell_of_tail (tail_of_costs est pack)

theorem strong_of_costs (s : SFC5.CubicRows) (est : Costs12) (pack : Packets12)
    (mixed : SFC3.Route.Mixed) (noSquare : SFC3.Route.NoSquare)
    (h1 : SFC5.Spectral 1) (h2 : SFC5.Spectral 2)
    (sp : SFC5.Joint.Both) (lift : SFC5.QuinticLift) : FC.Strong :=
  SFC5.Sieve.strong s (tail_of_costs est pack) mixed noSquare h1 h2 sp lift

end SFC12
#print SFC12.Costs12
#check SFC12.height_of_costs
#check SFC12.tail_of_costs
#check SFC12.mordell_of_costs
#check SFC12.strong_of_costs
#print axioms SFC12.plans
#print axioms SFC12.height_of_costs
#print axioms SFC12.tail_of_costs
#print axioms SFC12.mordell_of_costs
#print axioms SFC12.strong_of_costs
