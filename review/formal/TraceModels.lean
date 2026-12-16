import TracePoints

/-! Compare the reference and Frey arrays with actual affine
point counts, including the general Weierstrass equations for
27a1 and 54a1 and the signed twists at every good auxiliary prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace FC.Trace
open CRT

def model : ℕ → Model
  | 0 => ⟨0,0,1,0,-7⟩
  | 1 => ⟨1,-1,0,12,8⟩
  | 2 => ⟨0,1,0,-2,0⟩
  | 3 => ⟨0,0,0,3,0⟩
  | 4 => ⟨0,0,0,-3,6⟩
  | 5 => ⟨0,0,0,-24,48⟩
  | _ => ⟨0,0,0,24,-16⟩

def frey (a : ℕ) (b : ℤ) : Model := ⟨0,0,0,3*b, -(2*a)⟩

variable {q : ℕ} [Fact q.Prime]

theorem model_diff (j x : ℕ) :
    (model j).disc (x:ZMod q)=
      if j<2 then (curve j x:ZMod q) else 4*(curve j x:ZMod q) := by
  rcases j with _|_|_|_|_|_|j <;>
    simp [model,curve,Model.disc,Model.lin,Model.rhs] <;> ring_nf <;> simp

theorem model_char (hq : 5≤q) (j x : ℕ) :
    legendreSym q (curve j x)=quadraticChar (ZMod q) ((model j).disc (x:ZMod q)) := by
  rw [legendreSym,model_diff]
  split
  · rfl
  · exact (Model.four_square hq _).symm

theorem ref_exact (hq : 5≤q) (i : ℕ) :
    refTrace q i = (model (i/8)).trace q * legendreSym q (twist i) := by
  rw [Model.trace_eq _ hq,refTrace]
  simp only [ch_int]
  have he := sum_residues (q:=q) (fun x => quadraticChar (ZMod q) ((model (i/8)).disc x))
    (fun x => legendreSym q (curve (i/8) x)) (fun x _ => model_char hq (i/8) x)
  have hc (L : List ℕ) : (L >>= fun t => pure (t:ℤ)) = L.map (fun t : ℕ => (t:ℤ)) := by
    exact bind_pure_comp (fun t : ℕ => (t:ℤ)) L
  rw [hc,List.map_map]
  exact congrArg (fun m => -m * legendreSym q (twist i)) he

theorem frey_char (hq : 5≤q) (a : ℕ) (b : ℤ) (x : ℕ) :
    ch (characters q) ((x*x*x+3*res b q*x+2*(q-a%q))%q) =
      quadraticChar (ZMod q) ((frey a b).disc (x:ZMod q)) := by
  have h₀ : (q:ZMod q)=0 := ZMod.natCast_self q
  rw [ch_mod,Model.disc]
  have he : (frey a b).lin (x:ZMod q)=0 := by simp [frey,Model.lin]
  rw [he,zero_pow (by decide : 2≠0),zero_add,Model.four_square hq]
  congr 1
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.mod_lt _ (@Fact.out q.Prime).pos).le,
    h₀,ZMod.natCast_mod]
  simp only [Model.rhs,frey,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,res_cast,
    Int.cast_mul,Int.cast_neg,Int.cast_natCast,Int.cast_zero,Int.cast_ofNat]
  ring

theorem frey_exact (hq : 5≤q) (a : ℕ) (b : ℤ) :
    freyTrace q (a%q) (res b q) = (frey a b).trace q := by
  rw [Model.trace_eq _ hq,freyTrace,tr,terms]
  simp only [List.map_map,Function.comp_def]
  congr 1
  exact sum_residues (q:=q) _ _ (fun x _ => frey_char hq a b x)

end FC.Trace
#print axioms FC.Trace.ref_exact
#print axioms FC.Trace.frey_exact
