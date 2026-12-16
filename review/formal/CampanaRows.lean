import SmallLiterature
import SixtyHalf
import CampanaUniform

/-! A second route to the restricted seven-row premise.
Five signed cases are listed below. At (2,3,10) only a single
large-height orientation remains. At (2,5,5) the paper supplies a
comparison with the larger fifth power last, then a finite descent.
All four paper steps are explicit parameters of restrict. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace FC.Campana
open Papers Fibre Multiplicity Thirteen.Dual

structure FiveRows : Prop where
  bruin : Bruin
  pss : Direct 7 seven
  bruin8 : Direct 8 eight
  reverse8 : Reverse 8 revEight
  bruin9 : Direct 9 nine
  eleven : AtEleven

def TenthHeight : Prop := ∀ a b c : ℕ, Primitive (a^2) (b^3) (c^10) →
    2≤c → 2∣b → ¬2∣c → ¬3∣c → c^10 < b^3 → b^3+c^10=a^2 →
    2^288 < b^3 → b^3 < 2^768

def TenthFinite : Prop := ∀ a b c : ℕ, Primitive (a^2) (b^3) (c^10) →
    2≤c → b^3+c^10=a^2 → max (b^3) (c^10) < 2^768 → False

def FifthComparison : Prop := ∀ a b c : ℕ, Primitive (a^2) (b^5) (c^5) → b^5 ≤ c^5 →
    Resolved (lg (max (b^5) (c^5))) (lg 1)

def FifthFinite : Prop := ∀ a b c : ℕ, Primitive (a^2) (b^5) (c^5) →
    mx (a^2) (b^5) (c^5) < 2^32768 → False

theorem FifthComparison.remove (h : FifthComparison) (f : FifthFinite) : Excludes 2 5 5 := by
  have aux : ∀ a b c : ℕ, Primitive (a^2) (b^5) (c^5) → b^5 ≤ c^5 → False := by
    intro a b c hp hh
    apply f a b c hp
    simpa only [cap,one_pow,mul_one] using (h a b c hp hh).height hp (by decide)
  intro a b c hp
  rcases le_total (b^5) (c^5) with hh|hh
  · exact aux a b c hp hh
  exact aux a c b (prim23 hp) hh

theorem FiveRows.restrict (s : FiveRows) (g : ATG.Geometric)
    (t : TenthHeight) (tf : TenthFinite) (h : FifthComparison) (f : FifthFinite) :
    Restricted where
  cubic := by
    intro n a b c hn hp hc _ h10
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · exact direct_case (t:=seven.tail) (by decide) s.pss hp hc
    · exact both_cases (t:=eight.tail) (by decide) s.bruin8 s.reverse8 hp hc
    · exact direct_case (t:=nine.tail) (by decide) s.bruin9 hp hc
    · have big := (h10 rfl).2
      obtain ⟨⟨hb,_,h₂,h₃⟩,hs,he⟩ := Sixty.restrictions g hp big
      rw [max_eq_left hs.le] at big
      exact (tf a b c hp hc he (by rw [max_eq_left hs.le];exact t a b c hp hc hb h₂ h₃ hs he big)).elim
    · exact direct_case (t:=[]) (by decide) s.eleven hp hc
  quartic := fun _ _ _ h _ _ => diff_rows s.bruin h
  fifth := fun _ _ _ hp _ _ => h.remove f _ _ _ hp

end FC.Campana
#print axioms FC.Campana.FifthComparison.remove
#print axioms FC.Campana.FiveRows.restrict
