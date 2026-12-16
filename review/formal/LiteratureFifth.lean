import LiteratureSigns

/-! Bruin's two signed equations at (2,4,5) and the equal
fifth-power theorem of Darmon and Merel. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace FC.Papers

structure Bruin : Prop where
  sum : ∀ a b c : ℕ, 0<a → 0<b → 0<c → b.Coprime c → a^2+b^4=c^5 → False
  diff : ∀ (a b : ℕ) (z : ℤ), 0<a → 0<b → z≠0 → b.Coprime z.natAbs →
    (a:ℤ)^2-(b:ℤ)^4=z^5 →
    (a=122 ∧ b=11 ∧ z=3) ∨ (a=7 ∧ b=3 ∧ z= -2)

def DarmonMerel : Prop :=
  ∀ (y z : ℤ) (a : ℕ), y≠0 → z≠0 → 0<a → y.natAbs.Coprime z.natAbs →
    y^5+z^5=(a:ℤ)^2 → y.natAbs=1 ∧ z.natAbs=1 ∧ a=1

def bruinRows : List Triple := [(122,11,3),(7,3,2)]

theorem Bruin.covers (h : Bruin) : Covers 2 4 5 := by
  intro a b c hp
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
  apply check_sound (T:=bruinRows) (by decide +kernel)
  rw [← hc']
  rcases hd with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem DarmonMerel.excludes (h : DarmonMerel) : Excludes 2 5 5 := by
  intro a b c hp
  obtain ⟨ha,hb,hc,hg⟩ := bases (by decide) (by decide) (by decide) hp
  have hh : ∃ y z : ℤ, y^5+z^5=(a:ℤ)^2 ∧ y.natAbs=b ∧ z.natAbs=c := by
    rcases hp.2.2.2.2.2.2 with he|he|he
    · have hh : (a:ℤ)^2+(b:ℤ)^5=(c:ℤ)^5 := by exact_mod_cast he
      exact ⟨-(b:ℤ),c,by linarith,by simp,rfl⟩
    · have hh : (a:ℤ)^2+(c:ℤ)^5=(b:ℤ)^5 := by exact_mod_cast he
      exact ⟨b,-(c:ℤ),by linarith,rfl,by simp⟩
    · exact ⟨b,c,by exact_mod_cast he,rfl,rfl⟩
  obtain ⟨y,z,he,hy,hz⟩ := hh
  obtain ⟨hu,hv,rfl⟩ := h y z a (by omega) (by omega) ha (by rw [hy,hz];exact hg) he
  have := hp.2.2.2.2.2.2
  norm_num [show b=1 by omega,show c=1 by omega] at this

end FC.Papers
#print axioms FC.Papers.Bruin.covers
#print axioms FC.Papers.DarmonMerel.excludes
