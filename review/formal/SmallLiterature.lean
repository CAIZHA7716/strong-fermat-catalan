import SmallSignatures

/- Translate the signed classical statements to the seven restricted rows.
   This comparison uses no geometric assumption and no native computation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace FC.Multiplicity
open Papers

structure SignedRows : Prop where
  bruin : Bruin
  equalFifth : DarmonMerel
  pss : Direct 7 seven
  bruin8 : Direct 8 eight
  reverse8 : Reverse 8 revEight
  bruin9 : Direct 9 nine
  brown : Direct 10 basic
  dahmen : Reverse 10 []
  eleven : AtEleven

variable {a b c n : ℕ} {t u : List Triple}

theorem diff_rows (h : Bruin) (hp : Primitive (a^2) (b^4) (c^5)) :
    (a,b,c) ∈ bruinRows := by
  obtain ⟨ha,hb,hc,hg⟩ := bases (by decide) (by decide) (by decide) hp
  have hn : (c:ℤ)≠0 := by omega
  have hx : ∃ z : ℤ, (a:ℤ)^2-(b:ℤ)^4=z^5 ∧ z.natAbs=c := by
    rcases hp.2.2.2.2.2.2 with he|he|he
    · exact (h.sum _ _ _ ha hb hc hg he).elim
    · have hh : (a:ℤ)^2+(c:ℤ)^5=(b:ℤ)^4 := by exact_mod_cast he
      exact ⟨-(c:ℤ),by linarith,by simp⟩
    · have hh : (b:ℤ)^4+(c:ℤ)^5=(a:ℤ)^2 := by exact_mod_cast he
      exact ⟨c,by linarith,rfl⟩
  obtain ⟨z,hz,hc'⟩ := hx
  have hd := h.diff a b z ha hb (by omega) (by rw [hc'];exact hg) hz
  rw [← hc']
  rcases hd with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem remove_unit (hc : 2≤c) (h : (a,b,c) ∈ (3,2,1)::t) : (a,b,c)∈t := by
  rcases List.mem_cons.mp h with e|h'
  · simp only [Prod.mk.injEq] at e
    omega
  exact h'

theorem direct_case (ho : Odd n) (hd : Direct n ((3,2,1)::t))
    (hp : Primitive (a^2) (b^3) (c^n)) (hc : 2≤c) : (a,b,c) ∈ t := by
  obtain ⟨y,z,h,rfl,rfl⟩ := odd_sign ho hp
  exact remove_unit hc (hd _ _ _ h)

theorem both_cases (hn : 0<n) (hd : Direct n ((3,2,1)::t)) (hr : Reverse n u)
    (hp : Primitive (a^2) (b^3) (c^n)) (hc : 2≤c) : (a,b,c) ∈ t++u := by
  apply List.mem_append.mpr
  rcases orientations hn hp with ⟨y,z,h,rfl,rfl⟩|⟨_,he⟩
  · exact Or.inl (remove_unit hc (hd _ _ _ h))
  obtain ⟨ha,hb,hc',hg⟩ := bases (by decide) (by decide) hn.ne' hp
  exact Or.inr (hr a b c ha hb hc' hg he)

theorem SignedRows.restrict (s : SignedRows) : Restricted where
  cubic := by
    intro n a b c hn hp hc _ _
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · exact direct_case (t:=seven.tail) (by decide) s.pss hp hc
    · exact both_cases (t:=eight.tail) (by decide) s.bruin8 s.reverse8 hp hc
    · exact direct_case (t:=nine.tail) (by decide) s.bruin9 hp hc
    · exact both_cases (t:=[]) (by decide) s.brown s.dahmen hp hc
    · exact direct_case (t:=[]) (by decide) s.eleven hp hc
  quartic := fun _ _ _ h _ _ => diff_rows s.bruin h
  fifth := fun _ _ _ h _ _ => s.equalFifth.excludes _ _ _ h

end FC.Multiplicity
#print axioms FC.Multiplicity.SignedRows.restrict
