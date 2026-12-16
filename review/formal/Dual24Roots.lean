import Dual24RootsLabel

/-! Existence of the dual 24-label table over a specified finite
Galois subfield of the complex numbers. One cube root suffices per
quartic root, and the other five labels are explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace FC.Thirteen.Dual.Roots
open Jet Fibre Polynomial
variable {b c W : ℂ} {t : ℤ} {N : ℕ}

theorem lift_root (hb : b≠0) (hc : c≠0) (hw : Poles.fibre W (b/c)) :
    ∃ u : ℂ, fiber b c u ∧ (parameter u)^2=W := by
  obtain ⟨T,ht⟩ := IsAlgClosed.exists_pow_nat_eq W (by decide : 0<2)
  have h₁ : W≠1 := by
    intro h
    rw [h] at hw
    norm_num [Poles.fibre,hb,hc] at hw
  have hn : T+1≠0 := by
    intro h
    have : T= -1 := by linear_combination h
    exact h₁ (by rw [←ht,this];norm_num)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((T-1)/(T+1)) (by decide : 0<3)
  have h := (eq_div_iff hn).mp hu
  have he : T*(1-u^3)=1+u^3 := by linear_combination -h
  have hx : 1-u^3≠0 := by
    intro e
    rw [e,← sub_eq_zero.mp e] at he
    norm_num at he
  have hr : relation b c T := by
    unfold Poles.fibre at hw
    rw [←ht] at hw
    field_simp at hw
    unfold relation
    linear_combination hw
  have hp : parameter u=T := (div_eq_iff hx).mpr he.symm
  exact ⟨u,(relation_iff hx he).mp hr,by rw [hp,ht]⟩

def polynomial (t : ℤ) (N : ℕ) : Polynomial ℚ :=
  (X^2+X+1)*(C (N:ℚ)*(4*X^3*(X^3-2)^3*(2*X^3-1)^3) -
    C (t:ℚ)*((1-X^3)^2*(1+X^3)^6))

theorem polynomial_ne (ht : t≠0) (N : ℕ) : polynomial t N≠0 := by
  intro hh
  have he := congrArg (eval (0:ℚ)) hh
  norm_num [polynomial,ht] at he

abbrev extension (t : ℤ) (N : ℕ) := hull (polynomial t N)

theorem member (ht : t≠0) {x : ℂ} (h : x^2+x+1=0 ∨ fiber (t:ℂ) (N:ℂ) x) :
    x∈extension t N := by
  apply hull.mem _ (polynomial_ne ht N)
  simp only [polynomial,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,aeval_X,
    mul_eq_zero,sub_eq_zero,map_natCast,map_intCast]
  exact h

theorem exists_table (ht : t≠0) (hn : 0<N) : Nonempty (Table (extension t N) t N) := by
  obtain ⟨z,hz⟩ := Project24.Roots.exists_zeta
  obtain ⟨W,hW⟩ := Project24.Roots.choose_four ((((t:ℚ)/N):ℚ):ℂ)
  have hf (i : Fin 4) : Poles.fibre (W i) ((t:ℂ)/(N:ℂ)) := by
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using hW.fibre i
  choose f hroot hsq using fun i =>
    lift_root (by exact_mod_cast ht) (by exact_mod_cast hn.ne') (hf i)
  let a : extension t N := ⟨z,member ht (Or.inl hz)⟩
  let g (i : Fin 4) : extension t N := ⟨f i,member ht (Or.inr (hroot i))⟩
  let φ : extension t N →+* ℂ := (extension t N).val.toRingHom
  have he : φ a=z := rfl
  have hh (i) : φ (g i)=f i := rfl
  have hp (i) : φ (parameter (g i))=parameter (f i) := by
    simp only [parameter,map_div₀,map_add,map_sub,map_pow,map_one,hh]
  refine ⟨⟨a,?_,g,?_,?_⟩⟩
  · apply φ.injective
    simpa only [map_pow,map_add,map_zero,map_one,he] using hz
  · intro i
    unfold fiber num den
    apply φ.injective
    simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,map_one,map_natCast,map_intCast,hh]
    exact hroot i
  intro x
  apply φ.injective
  simp only [map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_ratCast,hp,hsq]
  exact hW (φ x)

def subfield (t : ℤ) (N : ℕ) : Subfield ℂ := (extension t N).toSubfield

instance numberSubfield (t : ℤ) (N : ℕ) : NumberField (subfield t N) := hull.nf _
instance galoisSubfield (t : ℤ) (N : ℕ) : IsGalois ℚ (subfield t N) := hull.normal _

def canonical (ht : t≠0) (hn : 0<N) : Table (subfield t N) t N :=
  Classical.choice (exists_table ht hn)

theorem exists_data (ht : t≠0) (h₁ : t≠(N:ℤ)) (hn : 0<N) :
    ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L)
      (z : L) (W : Fin 4 → L) (U : Fin 4 → PairIdx 3 → L),
      z^2+z+1=0 ∧ Project24.Roots.Factors (((t:ℚ)/N:ℚ):L) W ∧
      (∀ i k, fiber (t:L) (N:L) (U i k)) ∧ (∀ i k, (parameter (U i k))^2=W i) ∧
      Function.Injective (fun i : Quad => U i.1 i.2) := by
  let s := canonical ht hn
  exact ⟨subfield t N,inferInstance,inferInstance,s.z,s.W,s.U,s.hz,s.factors,
    s.fiber_all ht,s.square ht hn,s.injective ht h₁ hn⟩

end FC.Thirteen.Dual.Roots
#print axioms FC.Thirteen.Dual.Roots.exists_data
#print axioms FC.Thirteen.Dual.Roots.numberSubfield
#print axioms FC.Thirteen.Dual.Roots.galoisSubfield
