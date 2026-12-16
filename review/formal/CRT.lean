import Meeting

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace FC.CRT

structure Slice where
  q : ℕ
  mask : ℕ
deriving Repr

structure Plan where
  left : List ℕ
  right : List ℕ
deriving Repr

def res (x : ℤ) (q : ℕ) : ℕ := (x % (q:ℤ)).toNat
def accepts (Y T : ℕ) (s : Slice) : Bool :=
  s.mask.testBit (res ((T:ℤ)-Y) s.q)

def Valid (Y T : ℕ) (S : List Slice) := ∀ s∈S, 0<s.q ∧ accepts Y T s=true

theorem res_reduced (Y T q : ℕ) : res (↑(T%q)-(Y:ℤ)) q=res ((T:ℤ)-Y) q := by
  unfold res
  rw [Int.natCast_emod,Int.sub_emod,Int.emod_emod,←Int.sub_emod]

def weight (M q : ℕ) : ℕ := (M/q) * ((M/q)^(q-2)%q)
def total (M : ℕ) (S : List Slice) : ℕ := (S.map (fun s => weight M s.q)).sum
def weighted (M : ℕ) (S : List Slice) := S.all fun s => decide (M ∣ weight M s.q * s.q)

def partials (M Y : ℕ) : List Slice → List ℕ
  | [] => [0]
  | s::ss =>
    let rest := partials M Y ss
    let w := weight M s.q
    ((List.range s.q).filter (fun i => accepts Y i s)).flatMap fun i =>
      let x := w*i
      rest.map fun r => (x+r)%M

theorem partials_sound {M Y T : ℕ} {S : List Slice} (hM : 0<M)
    (h : Valid Y T S) (hw : weighted M S=true) :
    ∃ l ∈ partials M Y S, l < M ∧ l ≡ total M S * T [MOD M] := by
  induction S with
  | nil => exact ⟨0,by simp [partials],hM,by simp [total,Nat.ModEq]⟩
  | cons s L ih =>
    have hs := h s (by simp)
    simp only [weighted,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨r,hr,_,hr'⟩ := ih (fun t ht => h t (by simp [ht])) hw.2
    let w := weight M s.q
    have hm : T%s.q ∈ ((List.range s.q).filter (fun i => accepts Y i s)) := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (Nat.mod_lt _ hs.1),?_⟩
      simp only [accepts,res_reduced]
      exact hs.2
    refine ⟨(w*(T%s.q)+r)%M,?_, Nat.mod_lt _ hM,?_⟩
    · exact List.mem_flatMap.mpr ⟨T%s.q,hm,List.mem_map.mpr ⟨r,hr,rfl⟩⟩
    · have h1 : w*(T%s.q) ≡ w*T [MOD M] := ((Nat.mod_modEq T s.q).mul_left' w).of_dvd hw.1
      have h2 : total M (s::L)=w+total M L := by simp [total,w]
      rw [h2,Nat.add_mul]
      exact (Nat.mod_modEq _ _).trans (h1.add hr')

def rightTest (Y c : ℕ) (rest : List Slice) (T : ℕ) : Bool :=
  decide (2*Y<T ∨ T=Y ∨ ((T:ℤ)-Y).natAbs.gcd c ≠ 1) ||
    !(rest.all (accepts Y T))

def part (S : List Slice) (qs : List ℕ) := S.filter fun s => qs.contains s.q
def spare (S : List Slice) (p : Plan) :=
  S.filter fun s => !(p.left.contains s.q || p.right.contains s.q)

def verify (Y c : ℕ) (S : List Slice) (p : Plan) : Bool :=
  let L := part S p.left
  let R := part S p.right
  let M := ((L++R).map Slice.q).prod
  decide (2*Y < M) && weighted M L && weighted M R &&
    decide ((total M L+total M R)%M=1) &&
    meeting M (2*Y) (rightTest Y c (spare S p)) (partials M Y L) (partials M Y R)

theorem Valid.filter {Y T : ℕ} {S : List Slice} (h : Valid Y T S) (f : Slice → Bool) :
    Valid Y T (S.filter f) := by
  intro s hs
  exact h s (List.mem_filter.mp hs).1

theorem verify_sound {Y c T : ℕ} {S : List Slice} {p : Plan}
    (h : Valid Y T S) (ht : T ≤ 2*Y) (h0 : T ≠ Y) (hg : ((T:ℤ)-Y).natAbs.gcd c = 1)
    (check : verify Y c S p=true) : False := by
  let L := part S p.left
  let R := part S p.right
  let M := ((L++R).map Slice.q).prod
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at check
  have hm : 2*Y<M := check.1.1.1.1
  obtain ⟨l,hl,hlm,he⟩ := partials_sound (M:=M) (S:=L) (by omega) (h.filter _) check.1.1.1.2
  obtain ⟨r,hr,hrm,he'⟩ := partials_sound (M:=M) (S:=R) (by omega) (h.filter _) check.1.1.2
  have hi : total M L+total M R ≡ 1 [MOD M] := by
    have hh : (total M L+total M R)%M=1 := check.1.2
    change (total M L+total M R)%M=1%M
    have hY : 0<Y := by omega
    rw [Nat.mod_eq_of_lt (by omega : 1<M),hh]
  have ha : l+r ≡ T [MOD M] := by
    have hsum := he.add he'
    rw [←Nat.add_mul] at hsum
    simpa using hsum.trans (hi.mul_right T)
  have htst := meeting_sound hl hr hlm hrm ht hm ha check.2
  have hrest : (spare S p).all (accepts Y T)=true :=
    List.all_eq_true.mpr fun s hs => ((h.filter _) s hs).2
  simp only [rightTest,hrest,hg,not_lt_of_ge ht,h0,ne_eq,not_true_eq_false,or_self] at htst
  contradiction

end FC.CRT
#print axioms FC.CRT.partials_sound
#print axioms FC.CRT.verify_sound
