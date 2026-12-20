import RealFactors

namespace SFC3.Count
open Signs

/-- Signs.Roots has no constructor for a quadratic with no finite real roots. -/
def Table (j : Coeff ℝ) (l : List ℝ) : Prop :=
  Roots j l ∨ (l = [] ∧ ∀ x : ℝ, eval j x ≠ 0)

variable {j : Coeff ℝ} {l : List ℝ}

theorem Table.ordered (h : Table j l) : l.Pairwise (· < ·) := by
  rcases h with h|⟨rfl,_⟩
  · exact h.ordered
  · simp

theorem Table.complete (h : Table j l) (x : ℝ) : eval j x = 0 ↔ x ∈ l := by
  rcases h with h|⟨rfl,hn⟩
  · exact h.complete x
  · simp [hn x]

theorem Table.nonempty (h : Table j l) (he : 0 < l.length) : Roots j l := by
  rcases h with h|⟨rfl,_⟩
  · exact h
  · simp at he

theorem count_quad (ha : j.a = 0) (hd : disc j ≠ 0) :
    ∃ l : List ℝ, Table j l ∧ l.length = count j := by
  have e := quad_disc ha
  have hb : j.b ≠ 0 := by
    intro h
    exact hd (by rw [e,h];ring)
  have hn : j.c^2-4*j.b*j.d ≠ 0 := by
    intro h
    exact hd (by rw [e,h,mul_zero])
  have he (x : ℝ) : eval j x = j.b*x^2+j.c*x+j.d := by simp [eval,ha]
  rcases lt_or_gt_of_ne hn with neg|pos
  · have hneg : disc j < 0 := e.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) neg)
    refine ⟨[],Or.inr ⟨rfl,?_⟩,by simp [count,ha,hneg.not_gt]⟩
    intro x hx
    have hp := quad_positive hb neg x
    rw [← he x,hx,zero_div] at hp
    exact (lt_irrefl _) hp
  · have hpos : 0 < disc j := (mul_pos (sq_pos_of_ne_zero hb) pos).trans_eq e.symm
    obtain ⟨α,β,lt,hf⟩ := quad_split hb pos
    exact ⟨[α,β],Or.inl (.two α β lt hb (fun x => (he x).trans (hf x))),
      by simp [count,ha,hpos]⟩

theorem insert_root {u α β : ℝ} (ha : j.a ≠ 0) (lt : α < β)
    (ne₁ : u ≠ α) (ne₂ : u ≠ β)
    (e : ∀ x, eval j x = (x-u)*(j.a*(x-α)*(x-β))) :
    ∃ l : List ℝ, Roots j l ∧ l.length = 3 := by
  rcases lt_or_gt_of_ne ne₁ with h|h
  · exact ⟨[u,α,β],.three u α β h lt ha (fun x => by rw [e]; ring),rfl⟩
  rcases lt_or_gt_of_ne ne₂ with k|k
  · exact ⟨[α,u,β],.three α u β h k ha (fun x => by rw [e]; ring),rfl⟩
  · exact ⟨[α,β,u],.three α β u lt k ha (fun x => by rw [e]; ring),rfl⟩

theorem count_cubic (ha : j.a ≠ 0) (hd : disc j ≠ 0) :
    ∃ l : List ℝ, Roots j l ∧ l.length = count j := by
  obtain ⟨u,hu⟩ := cubic_root ha
  obtain ⟨v,w,he,e⟩ := divide hu
  have hm : j.a*u^2+v*u+w ≠ 0 := by
    intro h
    exact hd (by rw [e,h];ring)
  have hn : v^2-4*j.a*w ≠ 0 := by
    intro h
    exact hd (by rw [e,h,mul_zero])
  rcases lt_or_gt_of_ne hn with neg|pos
  · have hneg : disc j < 0 := e.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hm) neg)
    refine ⟨[u],.single u (fun x => (j.a*x^2+v*x+w)/j.a) ha (quad_positive ha neg) ?_,
      by simp [count,ha,hneg.not_gt]⟩
    intro x
    rw [he]
    field_simp
  · have hpos : 0 < disc j := (mul_pos (sq_pos_of_ne_zero hm) pos).trans_eq e.symm
    obtain ⟨α,β,lt,hf⟩ := quad_split ha pos
    have ne₁ : u ≠ α := fun h => hm (by rw [hf,h,sub_self];ring)
    have ne₂ : u ≠ β := fun h => hm (by rw [hf,h,sub_self];ring)
    obtain ⟨l,hl,hn⟩ := insert_root ha lt ne₁ ne₂ (fun x => by rw [he,hf])
    exact ⟨l,hl,by simp [hn,count,ha,hpos]⟩

theorem real_count (hd : disc j ≠ 0) :
    ∃ l : List ℝ, Table j l ∧ l.length = count j := by
  by_cases ha : j.a = 0
  · exact count_quad ha hd
  obtain ⟨l,hl,he⟩ := count_cubic ha hd
  exact ⟨l,Or.inl hl,he⟩

end SFC3.Count
