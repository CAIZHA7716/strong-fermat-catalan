import Basis

/-! Pass from positive power values in any order to the signed
equations used by the cited results. In the even case the reversed
sign must be handled separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace FC.Papers
variable {a b c i j k n : ℕ}

def signed (k a : ℕ) (y z : ℤ) :=
  0<a ∧ y≠0 ∧ z≠0 ∧ y.natAbs.Coprime z.natAbs ∧ (a:ℤ)^2+y^3=z^k

theorem bases (hi : i≠0) (hj : j≠0) (hk : k≠0)
    (hp : Primitive (a^i) (b^j) (c^k)) :
    0<a ∧ 0<b ∧ 0<c ∧ b.Coprime c := by
  obtain ⟨ha,hb,hc,_,_,hg,_⟩ := hp
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h;simp [show a=0 by omega,zero_pow hi] at ha
  · by_contra! h;simp [show b=0 by omega,zero_pow hj] at hb
  · by_contra! h;simp [show c=0 by omega,zero_pow hk] at hc
  · have ht : (b^j).Coprime (c^k) := hg
    rwa [Nat.coprime_pow_left_iff (by omega),Nat.coprime_pow_right_iff (by omega)] at ht

theorem orientations (hn : 0<n) (hp : Primitive (a^2) (b^3) (c^n)) :
    (∃ y z : ℤ, signed n a y z ∧ y.natAbs=b ∧ z.natAbs=c) ∨
    (Even n ∧ a^2+c^n=b^3) := by
  obtain ⟨ha,hb,hc,hg⟩ := bases (by decide) (by decide) hn.ne' hp
  have hb' : (b:ℤ)≠0 := by omega
  have hc' : (c:ℤ)≠0 := by omega
  rcases hp.2.2.2.2.2.2 with he|he|he
  · exact .inl ⟨b,c,⟨ha,hb',hc',hg,by exact_mod_cast he⟩,rfl,rfl⟩
  · rcases Nat.even_or_odd n with hh|hh
    · exact .inr ⟨hh,he⟩
    have he' : (a:ℤ)^2+(c:ℤ)^n=(b:ℤ)^3 := by exact_mod_cast he
    refine .inl ⟨-(b:ℤ),-(c:ℤ),⟨ha,neg_ne_zero.mpr hb',neg_ne_zero.mpr hc',
      by simpa using hg,?_⟩,by simp,by simp⟩
    rw [hh.neg_pow];linarith
  · have he' : (b:ℤ)^3+(c:ℤ)^n=(a:ℤ)^2 := by exact_mod_cast he
    exact .inl ⟨-(b:ℤ),c,⟨ha,neg_ne_zero.mpr hb',hc',
      by simpa using hg,by linarith⟩,by simp,rfl⟩

theorem odd_sign (hn : Odd n) (hp : Primitive (a^2) (b^3) (c^n)) :
    ∃ y z : ℤ, signed n a y z ∧ y.natAbs=b ∧ z.natAbs=c := by
  apply (orientations hn.pos hp).resolve_right
  exact fun h => (Nat.not_even_iff_odd.mpr hn) h.1

def Direct (n : ℕ) (T : List Triple) :=
  ∀ (a : ℕ) (y z : ℤ), signed n a y z → (a,y.natAbs,z.natAbs)∈T

def Reverse (n : ℕ) (T : List Triple) :=
  ∀ a b c : ℕ, 0<a → 0<b → 0<c → b.Coprime c → a^2+c^n=b^3 → (a,b,c)∈T

def check (i j n : ℕ) (T : List Triple) :=
  T.all fun t => decide (canon (t.1^i) (t.2.1^j) (t.2.2^n) ∈ ten)

theorem check_sound {T : List Triple} (h : check i j k T=true) (ht : (a,b,c)∈T) :
    Listed (a^i) (b^j) (c^k) := by
  unfold Listed
  exact of_decide_eq_true (List.all_eq_true.mp h (a,b,c) ht)

theorem odd_cases {T : List Triple} (hn : Odd n) (h : Direct n T)
    (ht : check 2 3 n T=true) : Covers 2 3 n := by
  intro a b c hp
  obtain ⟨y,z,hg,rfl,rfl⟩ := odd_sign hn hp
  exact check_sound ht (h _ _ _ hg)

theorem even_cases {T U : List Triple} (hn : 0<n) (h : Direct n T) (hr : Reverse n U)
    (ht : check 2 3 n T=true) (hu : check 2 3 n U=true) : Covers 2 3 n := by
  intro a b c hp
  rcases orientations hn hp with ⟨y,z,hg,rfl,rfl⟩|⟨_,he⟩
  · exact check_sound ht (h _ _ _ hg)
  obtain ⟨ha,hb,hc,hg⟩ := bases (by decide) (by decide) hn.ne' hp
  exact check_sound hu (hr _ _ _ ha hb hc hg he)

end FC.Papers
#print axioms FC.Papers.odd_sign
#print axioms FC.Papers.even_cases
