import Gap
namespace SFC3.Six
variable {U V W : ℕ}

theorem special_small (t : Triple U V W) (h : Height U V W) (hw : 5^6 ≤ W)
    (he : E U V) : min U V ≤ 16*3^5 ∧ (2 ∣ W → min U V ≤ 3^5) := by
  have h32 : ¬32 ∣ U*V := fun hd => (Nat.not_lt_of_ge hw) (h.uv32 hd)
  obtain ⟨hu,hv⟩ := t.pos
  have e := t.sum
  have cap := h.cap
  rcases he with hb|hb
  · have hx := bad_cap t.full.1 hu (by omega) hb
      (fun hd => h32 (dvd_mul_of_dvd_left hd V))
    exact ⟨(min_le_left U V).trans hx.1,fun g =>
      (min_le_left U V).trans (hx.2 ((separate t.cop.2.1 (by decide : 1<2)).resolve_right
        (not_not.mpr g)))⟩
  · have hx := bad_cap t.full.2.1 hv (by omega) hb
      (fun hd => h32 (dvd_mul_of_dvd_right hd U))
    exact ⟨(min_le_right U V).trans hx.1,fun g =>
      (min_le_right U V).trans (hx.2 ((separate t.cop.2.2 (by decide : 1<2)).resolve_right
        (not_not.mpr g)))⟩

theorem narrow (t : Triple U V W) (h : Height U V W) (hw : 5^6 ≤ W) :
    ¬2 ∣ W ∧ W < 7^6 := by
  by_cases he : E U V
  · have hb := special_small t h hw he
    constructor
    · intro g
      have := hb.2 g
      exact (Nat.not_lt_of_ge hw) (h.evenSmall g (by omega))
    · by_contra g
      exact g (h.small3 (by have := hb.1; omega))
  · exact ⟨fun g => (Nat.not_lt_of_ge hw) (h.evenOrd g he),h.ordinary he⟩

theorem odd_pigeonhole (t : Triple U V W) (hw : 5^6 ≤ W) (ho : ¬2 ∣ W)
    (h7 : W < 7^6) : (¬3 ∣ U ∧ ¬5 ∣ U) ∨ (¬3 ∣ V ∧ ¬5 ∣ V) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : W ≠ 1)
  have hg := t.full.2.2.below_seven (by omega) h7 hp hd
  have hs : 3 ∣ W ∨ 5 ∣ W := by
    rcases hg with rfl|rfl|rfl
    · contradiction
    · exact Or.inl hd
    · exact Or.inr hd
  obtain ⟨a,b,c⟩ := t.cop
  have a3 := separate a (by decide : 1 < 3)
  have a5 := separate a (by decide : 1 < 5)
  have b3 := separate b (by decide : 1 < 3)
  have b5 := separate b (by decide : 1 < 5)
  have c3 := separate c (by decide : 1 < 3)
  have c5 := separate c (by decide : 1 < 5)
  omega

theorem min_bound (t : Triple U V W) (h : Height U V W) (hw : 5^6 ≤ W) :
    min U V ≤ 16 := by
  obtain ⟨ho,h7⟩ := narrow t h hw
  have h32 : ¬32 ∣ U*V := fun hd => (Nat.not_lt_of_ge hw) (h.uv32 hd)
  have aux (x : ℕ) (hx : 0 < x) (hb : x ≤ W) (hf : Full x)
      (hs : ¬3 ∣ x ∧ ¬5 ∣ x) (hn : ¬32 ∣ x) : x ≤ 16 := by
    have sm : Smooth x := by
      intro p hp hd
      rcases hf.below_seven hx (hb.trans_lt h7) hp hd with e|e|e
      · exact Or.inl e
      · exact Or.inr e
      · exact (hs.2 (e ▸ hd)).elim
    obtain ⟨i,hi⟩ := sm.two hx hs.1
    exact hi.le.trans (pow2_cap (dvd_of_eq hi.symm) hn)
  have he := t.sum
  rcases odd_pigeonhole t hw ho h7 with e|e
  · exact (min_le_left U V).trans (aux U t.pos.1 (by omega) t.full.1 e
      (fun hd => h32 (dvd_mul_of_dvd_left hd V)))
  · exact (min_le_right U V).trans (aux V t.pos.2 (by omega) t.full.2.1 e
      (fun hd => h32 (dvd_mul_of_dvd_right hd U)))

theorem cutoff (t : Triple U V W) (h : Height U V W) : W < 5^6 := by
  by_contra g
  have := min_bound t h (by omega)
  exact g (h.small9 (by omega))

theorem impossible (t : Triple U V W) (h : Height U V W) : False :=
  small_impossible t (cutoff t h)

end SFC3.Six
