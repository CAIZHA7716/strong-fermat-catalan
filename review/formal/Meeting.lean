import Mathlib.Data.Nat.ModEq
import Height23

/-! A meet-in-the-middle certificate for signed congruences.
T = Y + b, 0 ≤ T ≤ 2Y. Only a modular partition of unity is needed.
The verifier does not trust the suggested split, prime order or list lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace FC.CRT

def bins {α : Type} (n : ℕ) (key : α → ℕ) (xs : List α) : Array (List α) :=
  xs.foldl (fun a x => a.modify (key x) (x :: ·)) (Array.replicate n [])

theorem bins_keep {α : Type} {n : ℕ} {key : α → ℕ} {x : α} {xs : List α}
    (hm : x ∈ xs) (hn : key x < n) :
    x ∈ ((bins n key xs)[key x]?).getD [] := by
  have hgen (L : List α) (a : Array (List α)) (ha : key x < a.size)
      (h : x ∈ L ∨ x ∈ (a[key x]?).getD []) :
      x ∈ ((L.foldl (fun t y => t.modify (key y) (y :: ·)) a)[key x]?).getD [] := by
    induction L generalizing a with
    | nil => simpa using h
    | cons y ys ih =>
      rw [List.foldl_cons]
      apply ih _ (by simpa only [Array.size_modify])
      rw [Array.getElem?_modify]
      by_cases hy : key y=key x
      · rw [ite_eq_left hy,Array.getElem?_eq_getElem ha]
        rw [Array.getElem?_eq_getElem ha] at h
        simp only [Option.map_some,Option.getD_some,List.mem_cons] at h ⊢
        tauto
      · rw [ite_eq_right hy]
        have hn : x≠y := fun he => hy (congrArg key he.symm)
        simpa only [List.mem_cons,hn,false_or] using h
  exact hgen xs _ (by simpa) (Or.inl hm)

def fetch {α : Type} (a : Array (List α)) (i : ℕ) := (a[i]?).getD []

/-- One bucket for l+r=T, two for l+r=M+T. Test only coordinates near 0 or M. -/
def testRow (M D : ℕ) (ok : ℕ → Bool) (a : Array (List ℕ)) (r : ℕ) : Bool :=
  let h := (M-r)/D
  let test := fun (i : ℕ) => (fetch a i).all fun l => ok ((l+r)%M)
  test 0 && test h && test (h+1)

def meeting (M B : ℕ) (ok : ℕ → Bool) (ls rs : List ℕ) : Bool :=
  let D := max (B+1) (M/(ls.length+1)+1)
  let a := bins (M/D+1) (fun l => l/D) ls
  rs.all (testRow M D ok a)

theorem near {M l r T D : ℕ} (hl : l<M) (hr : r<M) (ht : T<D) (htm : T<M)
    (he : l+r ≡ T [MOD M]) :
    l/D=0 ∨ l/D=(M-r)/D ∨ l/D=(M-r)/D+1 := by
  change (l+r)%M = T%M at he
  rw [Nat.mod_eq_of_lt htm] at he
  by_cases h : l+r<M
  · rw [Nat.mod_eq_of_lt h] at he
    exact Or.inl (Nat.div_eq_of_lt (by omega))
  right
  rw [Nat.mod_eq_sub_mod (by omega : M≤l+r),Nat.mod_eq_of_lt (by omega : l+r-M<M)] at he
  have hd : 0<D := by omega
  have lo : (M-r)/D ≤ l/D := Nat.div_le_div_right (by omega)
  have ub : l/D < (M-r)/D+2 := by
    rw [Nat.div_lt_iff_lt_mul hd,Nat.add_mul,Nat.mul_comm ((M-r)/D)]
    have := Nat.mod_add_div (M-r) D
    have := Nat.mod_lt (M-r) hd
    omega
  omega

theorem meeting_sound {M B l r T : ℕ} {ls rs : List ℕ} {ok : ℕ → Bool}
    (hl : l ∈ ls) (hr : r ∈ rs) (hlm : l<M) (hrm : r<M) (ht : T≤B) (hm : B<M)
    (he : l+r ≡ T [MOD M]) (check : meeting M B ok ls rs=true) : ok T=true := by
  let D := max (B+1) (M/(ls.length+1)+1)
  have ht' : T<D := by unfold D;omega
  have hl' : l/D < M/D+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hlm.le)
  let a := bins (M/D+1) (fun l => l/D) ls
  have hmem : l ∈ fetch a (l/D) := bins_keep (key:=fun l => l/D) hl hl'
  have ha : testRow M D ok a r = true := List.all_eq_true.mp check r hr
  simp only [testRow,Bool.and_eq_true] at ha
  have hx : (fetch a (l/D)).all (fun l => ok ((l+r)%M)) = true := by
    rcases near hlm hrm ht' (by omega) he with h|h|h
    · rw [h];exact ha.1.1
    · rw [h];exact ha.1.2
    · rw [h];exact ha.2
  have hc := List.all_eq_true.mp hx l hmem
  change (l+r)%M=T%M at he
  rwa [he,Nat.mod_eq_of_lt (by omega : T<M)] at hc

end FC.CRT
#print axioms FC.CRT.bins_keep
#print axioms FC.CRT.meeting_sound
