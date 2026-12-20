import Recovery

namespace SFC3.Complete
open Signs SFC3.Lattice

variable {j : Coeff ℤ} {x y : ℤ}

def Segment.keep (t : Segment j) :=
  (List.ofFn t.rows).filter (fun z => decide (t.lo ≤ z.2 ∧ z.2 ≤ t.hi))

def cols (l : List (Segment j)) : List (ℤ × ℤ) :=
  (if |j.a| = 1 then [(1,0)] else []) ++
    (l.flatMap Segment.keep).filter (fun z => decide (|value j z.1 z.2| = 1))

theorem mem_cols {l : List (Segment j)} : (x,y) ∈ cols l ↔ Output l x y := by
  have ha : (x,y) ∈ (if |j.a| = 1 then [(1,0)] else []) ↔ x = 1 ∧ y = 0 ∧ |j.a| = 1 := by
    split <;> simp_all
  have he : (x,y) ∈ l.flatMap Segment.keep ↔ Hit l x y := by
    simp only [List.mem_flatMap,Segment.keep,List.mem_filter,List.mem_ofFn,decide_eq_true_eq,Hit]
    constructor
    · rintro ⟨t,ht,⟨i,hi⟩,hv⟩
      exact ⟨t,ht,i,hi,by rw [hi]; exact hv⟩
    · rintro ⟨t,ht,i,hi,hv⟩
      rw [hi] at hv
      exact ⟨t,ht,⟨i,hi⟩,hv⟩
  rw [cols,List.mem_append,ha,List.mem_filter,he,decide_eq_true_eq]
  rfl

variable {G : Cubic ℤ} {T : BasisMap ℤ} {d m B K g Y a b N z w : ℤ}
  {l : List (Segment (poly G T m))}

def results (G : Cubic ℤ) (T : BasisMap ℤ) (d m B : ℤ) (l : List (Segment (poly G T m))) :=
  (cols l).filterMap (fun xy => recover G T d m B xy.1 xy.2)

theorem mem_results : (a,b,N) ∈ results G T d m B l ↔
    ∃ x y, Output l x y ∧ recover G T d m B x y = some (a,b,N) := by
  rw [results,List.mem_filterMap]
  constructor
  · rintro ⟨⟨x,y⟩,h,he⟩
    exact ⟨x,y,mem_cols.mp h,he⟩
  · rintro ⟨x,y,h,he⟩
    exact ⟨(x,y),mem_cols.mpr h,he⟩

theorem results_sound (h : (a,b,N) ∈ results G T d m B l) :
    N = d*m^2 ∧ Solution a b d m B := by
  obtain ⟨_,_,_,e⟩ := mem_results.mp h
  exact ⟨(recover_sound e).1,(recover_sound e).2.1⟩

variable {ι : Type*} [Fintype ι] {R : ι → Row}

theorem results_iff (h : Checked G T d m g K B Y l) (hr : Good R) (ht : Certificate R T) :
    (a,b,N) ∈ results G T d m B l ↔ N = d*m^2 ∧ Solution a b d m B ∧
      ∃ z w, InL R z w ∧ Int.gcd z w = 1 ∧ |G.eval z w| = m ∧ G.H z w = -b := by
  constructor
  · intro e
    obtain ⟨x,y,_,hrc⟩ := mem_results.mp e
    obtain ⟨hn,s,hc,hf,hh⟩ := recover_sound hrc
    exact ⟨hn,s,_,_,ht.combine x y,hc,hf,hh⟩
  · rintro ⟨rfl,s,z,w,hz,hc,hf,hh⟩
    obtain ⟨x,y,_,_,ho,he⟩ := verify_one h hr ht s hz hc hf hh
    exact mem_results.mpr ⟨x,y,ho,he⟩

end SFC3.Complete
