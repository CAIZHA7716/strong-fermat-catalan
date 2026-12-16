import Uniform24Local

/-! C-side estimate for all denominators whose nonzero prime orders are at least 13. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
namespace FC.Thirteen.Dual.Uniform
open Jet Fibre Refined Real

variable {K : Type} [Field K] [CharZero K] {a b c N n : ℕ} {t : ℤ}

theorem estimate_of_sum (deep : Deep N) (r : Roots.Table K t (N))
    (s : Spectral.PlacesData K (b^3) (N)) {raw : Quad → ℕ → ℕ → ℝ}
    (hp : Primitive (a^2) (b^3) (N)) (ht : t.natAbs=b^3)
    (he : (((N:ℕ):ℤ)-t).natAbs=a^2)
    (hi : ∀ i,Tail.Irrational r.z (r.point i))
    (hs : Marked.Selected s r.z (r.z^2) r.point
      (fun q => choices q ((N).factorization q)) spectrum raw)
    {err : ℝ}
    (hsum : (∑ i, (Spectral.arch s r.z (r.z^2) r.point i -
        total s.p (row s.v r.z (r.z^2) r.point i)))+
        (∑ i, total s.p (adjust s.v r.z (r.z^2) r.point (b^3) i)) ≤
      (Fintype.card Quad:ℝ)*cTop (a^2) (b^3) (N) err) :
    cEstimate (a^2) (b^3) (N) err := by
  have ht' : t≠0 := by have := hp.2.1;omega
  have ha : 0<a := Nat.pos_of_ne_zero (fun e => by have := hp.1; simp [e] at this)
  let gain := fun i => FeeBridge.perUnit spectrum (raw i)
  let adj := adjust s.v r.z (r.z^2) r.point (b^3)
  let high := fun i => Spectral.arch s r.z (r.z^2) r.point i -
    total s.p (row s.v r.z (r.z^2) r.point i)
  have hr (i : Quad) : FeeBridge.RawAt s.p spectrum (raw i) (high i) := by
    have hf : fiber (t:K) ((N:ℕ):K) (r.point i) := r.fiber_all ht' i.1 i.2
    exact Tail.truncate (inf:=Spectral.arch s r.z (r.z^2) r.point i) matches_bands
      (eisen r.hz) supported s.positive (filled hp.2.1 hp.2.2.1 ha ht he hf s.normalized)
      (hs.offSupport i) (hs.spectral i (hi i))
  let H := cTop (a^2) (b^3) (N) err
  let f : Family (b^3) (N) Quad H (Fees.fee bands) := FeeBridge.family
      matches_bands s.p gain adj high (fun i => FeeBridge.raw_atPlaces matches_bands (hr i)) hsum
  have ledger : Nonempty (Ledger (N) (b^3) 13 0.052056 0 0.3741 0.1696
      (H + Fees.fee bands)) := by
    refine ⟨⟨f.S,f.right,f.left,f.two,f.three,mean f,global f,?_⟩⟩
    intro q hq
    have hq' := f.prime q hq
    have h₁ : demand q ((N).factorization q) ≤ mean f q := by
      apply local_le f hq
      intro l hl
      obtain ⟨E,inst,j,cols⟩ := hs.onSupport q hq l hl
      rw [show (Fintype.card Quad:ℝ)=24 by simp [Quad,PairIdx]]
      exact local_bound deep r (s.normalized q hq' l hl) hq' hp ht he
        (G:=fun i => gain i q l) cols
    unfold demand at h₁
    simp only [ite_self,add_zero]
    linarith only [h₁]
  obtain ⟨L⟩ := ledger
  have h := L.combine (by decide)
  rw [zero_mul] at h
  unfold H cTop at h
  unfold cEstimate
  linarith only [h,subtotal]

theorem c_estimate (deep : Deep N) (h : ATG.Geometric) (hp : Primitive (a^2) (b^3) (N)) :
    (a^2+N=b^3 ∧ Shape N) ∨ bothC (a^2) (b^3) (N) := by
  obtain ⟨t,ht,he,_⟩ := signed24 hp
  have ht' : t≠0 := by have := hp.2.1;omega
  have h₁ : t≠((N:ℕ):ℤ) := by have := hp.1;omega
  let L := Roots.subfield t (N)
  let r := Roots.canonical ht' hp.2.2.1
  let s := Spectral.Finite.places L (b^3) (N)
  have pair := eisen r.hz
  have hf (i : Quad) : fiber (t:L) ((N:ℕ):L) (r.point i) := r.fiber_all ht' i.1 i.2
  rcases exceptional_or_irrational hp ht he pair hf with h₀|hi
  · exact Or.inl h₀
  right
  have hc : Fintype.card Quad=24 := by simp [Quad,PairIdx]
  have hu := r.injective ht' h₁ hp.2.2.1
  obtain ⟨raw,sel⟩ := Marked.obtain_selected (b^3) (N)
    (fun q => choices q ((N).factorization q)) spectrum r.point supported h r.hz pair
    (fun q => finiteChoices _ _)
  refine ⟨estimate_of_sum deep r s hp ht he hi sel ?_,fun hj =>
    estimate_of_sum deep r s hp ht he hi sel ?_⟩
  · exact heights_coarse hp ht (order_ge le_rfl b) pair hc hu hf s.emb s.embeddings
      s.weight s.nonneg s.mass s.p s.v s.normalized
  exact heights_fine hp ht (order_ge le_rfl b) pair hc hu hf s.emb s.embeddings
    s.weight s.nonneg s.mass s.p s.v s.normalized hj


end FC.Thirteen.Dual.Uniform
#print axioms FC.Thirteen.Dual.Uniform.c_estimate
