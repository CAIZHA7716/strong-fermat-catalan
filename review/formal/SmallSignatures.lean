import MordellDescent
import PowerfulMain
import LiteratureFifth
import ATGAssembly

/- Small exponents in positive coordinates. The only solutions needed
   as external input have at least one simple prime factor in the
   indicated base. All unit last bases in the cubic family are internal. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace FC.Multiplicity
open Fibre Papers

variable {a b c n : ℕ}

theorem six_exact (hp : Primitive (a^2) (b^3) (c^6)) : a=3 ∧ b=2 ∧ c=1 := by
  rcases orientations (by decide) hp with ⟨y,z,h,hy,hz⟩|⟨_,he⟩
  · have ht := Mordell.plus _ _ _ h
    simp only [basic,List.mem_singleton,Prod.mk.injEq,hy,hz] at ht
    exact ht
  obtain ⟨ha,hb,hc,hg⟩ := bases (by decide) (by decide) (by decide) hp
  exact (List.not_mem_nil (Mordell.minus a b c ha hb hc hg he)).elim

theorem unit_exact (hp : Primitive (a^2) (b^3) 1) : a=3 ∧ b=2 :=
  (six_exact (c:=1) (by simpa only [one_pow] using hp)).imp_right And.left

theorem nonunit_of_multiple {d : ℕ} (hn : 0<n) (hdiv : d∣n)
    (h : ∀ {a b c : ℕ}, 2≤c → Primitive (a^2) (b^3) (c^d) → False)
    (hc : 2≤c) (hp : Primitive (a^2) (b^3) (c^n)) : False := by
  obtain ⟨m,rfl⟩ := hdiv
  have hm : m≠0 := right_ne_zero_of_mul hn.ne'
  rw [Nat.mul_comm d m,pow_mul] at hp
  exact h (hc.trans (Nat.le_self_pow hm c)) hp

theorem unit_cases (hn : 0<n)
    (h : ∀ {a b c : ℕ},2≤c → Primitive (a^2) (b^3) (c^n) → Listed (a^2) (b^3) (c^n)) :
    Covers 2 3 n := by
  intro a b c hp
  have hc := (bases (by decide) (by decide) hn.ne' hp).2.2.1
  by_cases hu : c=1
  · subst c
    simp only [one_pow] at hp ⊢
    exact Mordell.unit a b hp
  exact h (by omega) hp

theorem no_perfect_last (g : ATG.Principle)
    (hp : Primitive (a^2) (b^4) (c^5)) :
    ∀ r k : ℕ, 2≤k → c≠r^k := by
  rintro r k hk rfl
  rw [← pow_mul] at hp
  exact g.mixed le_rfl (by omega) a b r hp

/-- The nonunit list for exponent eight includes both orientations. -/
def rows (n : ℕ) : List Triple :=
  if n=7 then seven.tail else if n=8 then eight.tail ++ revEight
  else if n=9 then nine.tail else []

def small (n : ℕ) := n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11

theorem checked {n : ℕ} (h : small n) : check 2 3 n (rows n)=true := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

structure Restricted : Prop where
  cubic : ∀ n a b c : ℕ, small n → Primitive (a^2) (b^3) (c^n) →
    2≤c → Thin b → (n=10 → Thin c ∧ 2^288 < max (b^3) (c^n)) →
    (a,b,c)∈rows n
  quartic : ∀ a b c : ℕ, Primitive (a^2) (b^4) (c^5) → Thin b →
    (∀ r k : ℕ, 2≤k → c≠r^k) → (a,b,c)∈bruinRows
  fifth : ∀ a b c : ℕ, Primitive (a^2) (b^5) (c^5) → Thin b → Thin c → False

theorem Restricted.four (h : Restricted) (g : ATG.Principle) : Covers 2 4 5 :=
  fun _ _ _ hp => check_sound (T:=bruinRows) (by decide +kernel)
    (h.quartic _ _ _ hp (fourth_fifth g hp) (no_perfect_last g hp))

theorem Restricted.five (h : Restricted) (g : ATG.Principle) : Excludes 2 5 5 :=
  fun _ _ _ hp => (fifth_fifth g hp).elim (h.fifth _ _ _ hp)

end FC.Multiplicity
#print axioms FC.Multiplicity.six_exact
#print axioms FC.Multiplicity.unit_exact
#print axioms FC.Multiplicity.checked
#print axioms FC.Multiplicity.Restricted.four
#print axioms FC.Multiplicity.Restricted.five
