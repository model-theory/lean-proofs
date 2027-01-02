module

public import Formalized.P0160.CurveModel
public import Formalized.P0160.MainEstimate.Setup

/-!
# One curve for the entries of a matrix

Suppose that `E` is a field algebraic over `T(t)`, contained in the field at position `0`. Only
finitely many elements of `E` are needed to write the entries of a matrix over the composite of
`E` and the field at the positions in `P`. A generic point of a single plane curve over `T`
then suffices to express all entries as rational functions over the composite of `T` and the
field at `P`. This applies directly to the entries, even when their expressions have denominators.
-/

@[expose] public section

open P0102 Polynomial
open scoped IntermediateField

universe w

namespace P0160

/-- A finite family in a composite field uses only finitely many elements of the first field. -/
theorem exists_finset_of_mem_sup {L : Type*} [Field L] {E V : Subfield L}
    {ι : Type*} [Finite ι] {y : ι → L} (hy : ∀ i, y i ∈ E ⊔ V) :
    ∃ u : Finset E, ∀ i, y i ∈ Subfield.closure ((↑) '' (u : Set E) : Set L) ⊔ V := by
  classical
  have := Fintype.ofFinite ι
  let F (s : Finset E) := Subfield.closure ((↑) '' (s : Set E) : Set L) ⊔ V
  have hm : Monotone F := fun _ _ h =>
    sup_le_sup_right (Subfield.closure_mono (Set.image_mono (Finset.coe_subset.2 h))) _
  have hu : E ⊔ V ≤ ⨆ s, F s := by
    refine sup_le (fun x hx => ?_) (le_trans le_sup_right (le_iSup F ∅))
    let c : E := ⟨x, hx⟩
    let u : Finset E := {c}
    have h : x ∈ Subfield.closure ((↑) '' (u : Set E) : Set L) :=
      Subfield.subset_closure ⟨c, Finset.mem_singleton_self _, rfl⟩
    have h' : Subfield.closure ((↑) '' (u : Set E) : Set L) ≤ F u := le_sup_left
    exact le_iSup F u (h' h)
  choose s hs using fun i => (Subfield.mem_iSup_of_directed hm.directed_le).1 (hu (hy i))
  exact ⟨Finset.univ.biUnion s, fun i =>
    hm (Finset.subset_biUnion_of_mem s (Finset.mem_univ i)) (hs i)⟩

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T E : Subfield S.L} {t : S.L}

/-- A bivariate polynomial over `T`, regarded as a polynomial over the ambient field, still has
all coefficients in `T`. -/
theorem map_subtype_mem_polyRing (Q : Polynomial (Polynomial T)) :
    Q.map (Polynomial.mapRingHom T.subtype) ∈ polyRing T.toSubring := by
  intro i j
  rw [Polynomial.coeff_map]
  change ((Q.coeff j).map T.subtype).coeff i ∈ T.toSubring
  rw [Polynomial.coeff_map]
  exact Subtype.prop _

/-- Evaluating a polynomial over `T` at two elements of a larger field stays in that field. -/
theorem aevalAeval_mem_of_le (hTE : T ≤ E) {z : S.L} (ht : t ∈ E) (hz : z ∈ E)
    (Q : Polynomial (Polynomial T)) : aevalAeval t z Q ∈ E := by
  rw [← aevalAeval_map_subtype]
  exact aevalAeval_mem (V := E.toSubring) ht hz fun i j =>
    hTE (map_subtype_mem_polyRing Q i j)

/-- A finite family in `E` lies on one curve over `T`, with both coordinates still in `E`. -/
theorem exists_curvePoint_of_isAlgebraic (hT : IsBase S a b T) (hTE : T ≤ E)
    (hE : E ≤ S.sector a b {0}) (ht : t ∈ E) (htT : t ∉ T)
    (halg : ∀ c ∈ E, IsAlgebraic T⟮t⟯ c) {ι : Type*} [Finite ι] {y : ι → S.L}
    (hy : ∀ i, y i ∈ E) :
    ∃ Γ : CurvePoint S a b T, Γ.t ∈ E ∧ Γ.z ∈ E ∧
      ∀ i, y i ∈ Subfield.closure ((T : Set S.L) ∪ {Γ.t, Γ.z}) := by
  classical
  have := hT.closed
  have htr : Transcendental T t := fun h => htT (mem_of_isAlgebraic h)
  obtain ⟨x, hx, z, hz, G, hG, hroot, hsimple, hli, hfun⟩ :=
    exists_curve_model_of_isAlgebraic htr (y := y) fun i => halg _ (hy i)
  let M : IntermediateField T S.L := { E with algebraMap_mem' := fun c => hTE c.2 }
  have hM : IntermediateField.adjoin T (insert t (Set.range y)) ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [ht, hy i]
  have hxE : x ∈ E := hM hx
  have hzE : z ∈ E := hM hz
  -- The constant monomial and the first coordinate are linearly independent over T.
  have hD : 0 < G.natDegree := by
    rcases Nat.eq_zero_or_pos G.natDegree with h | h
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, map_one] at hroot
      exact absurd hroot one_ne_zero
    · exact h
  have hxT : x ∉ T := by
    intro h
    have h1 := linearIndependent_iff'.1 hli {(0, ⟨0, hD⟩), (1, ⟨0, hD⟩)}
      (fun ν => if ν.1 = 0 then -⟨x, h⟩ else 1) (by
        rw [Finset.sum_pair (fun h => by simp at h)]
        simp only [ite_true, pow_zero, mul_one, one_ne_zero, ite_false, pow_one, one_smul]
        change -x * 1 + x = 0
        ring) (1, ⟨0, hD⟩) (by simp)
    simp at h1
  let Γ : CurvePoint S a b T :=
    { t := x
      z := z
      G := G.map (Polynomial.mapRingHom T.subtype)
      t_mem := hE hxE
      z_mem := hE hzE
      t_notMem := hxT
      coeff_mem := map_subtype_mem_polyRing G
      monic := hG.map _
      root := by rwa [aevalAeval_map_subtype]
      simple := by rwa [Polynomial.derivative_map, aevalAeval_map_subtype]
      linearIndependent := by rwa [hG.natDegree_map] }
  refine ⟨Γ, hxE, hzE, fun i => ?_⟩
  let K := Subfield.closure ((T : Set S.L) ∪ {x, z})
  have hTK : T ≤ K := fun _ hc => Subfield.subset_closure (.inl hc)
  have hxK : x ∈ K := Subfield.subset_closure (.inr (Set.mem_insert _ _))
  have hzK : z ∈ K := Subfield.subset_closure (.inr (Set.mem_insert_of_mem _ rfl))
  obtain ⟨p, q, hq, hpq⟩ := hfun i
  have hqK : aeval x q ∈ K := by
    rw [← aevalAeval_C (y := z)]
    exact aevalAeval_mem_of_le hTK hxK hzK _
  change y i ∈ K
  rw [← mul_div_cancel_left₀ (y i) hq, hpq]
  exact div_mem (aevalAeval_mem_of_le hTK hxK hzK p) hqK

/-- The field of the curve after adjoining `V` is contained in the given composite field. -/
theorem CurvePoint.closure_le_sup {Γ : CurvePoint S a b T} (hTE : T ≤ E)
    (ht : Γ.t ∈ E) (hz : Γ.z ∈ E) (V : Subfield S.L) :
    Subfield.closure (((T ⊔ V : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z}) ≤ E ⊔ V := by
  refine Subfield.closure_le.2 ?_
  rintro c (hc | hc)
  · exact sup_le_sup_right hTE V hc
  · refine (le_sup_left : E ≤ E ⊔ V) ?_
    rcases hc with rfl | rfl
    exacts [ht, hz]

/-- One curve works for a finite family over a composite field, for any second field `V`. -/
theorem exists_curvePoint_sup (hT : IsBase S a b T) (hTE : T ≤ E)
    (hE : E ≤ S.sector a b {0}) (ht : t ∈ E) (htT : t ∉ T)
    (halg : ∀ c ∈ E, IsAlgebraic T⟮t⟯ c) {V : Subfield S.L} {ι : Type*} [Finite ι]
    {y : ι → S.L} (hy : ∀ i, y i ∈ E ⊔ V) :
    ∃ Γ : CurvePoint S a b T, Γ.t ∈ E ∧ Γ.z ∈ E ∧
      ∀ i, y i ∈ Subfield.closure (((T ⊔ V : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z}) := by
  obtain ⟨u, hu⟩ := exists_finset_of_mem_sup hy
  obtain ⟨Γ, htE, hzE, hΓ⟩ := exists_curvePoint_of_isAlgebraic hT hTE hE ht htT halg
    (y := fun j : u => (j.val : S.L)) fun j => j.val.prop
  let K := Subfield.closure (((T ⊔ V : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z})
  have hK : Subfield.closure ((T : Set S.L) ∪ {Γ.t, Γ.z}) ≤ K :=
    Subfield.closure_mono (Set.union_subset_union_left _
      (show (T : Set S.L) ⊆ (T ⊔ V : Subfield S.L) from (le_sup_left : T ≤ T ⊔ V)))
  have huK : Subfield.closure ((↑) '' (u : Set E) : Set S.L) ≤ K := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    exact hK (hΓ ⟨c, hc⟩)
  have hVK : V ≤ K := fun _ hc =>
    Subfield.subset_closure (.inl ((le_sup_right : V ≤ T ⊔ V) hc))
  exact ⟨Γ, htE, hzE, fun i => sup_le huK hVK (hu i)⟩

/-- **A common curve for a matrix** with entries over the field generated by `E` and the elements
with positions in `P`. All entries belong to the function field of this curve over the field
generated by `T` and the elements with positions in `P`. -/
theorem exists_curvePoint_matrix (hT : IsBase S a b T) (hTE : T ≤ E)
    (hE : E ≤ S.sector a b {0}) (ht : t ∈ E) (htT : t ∉ T)
    (halg : ∀ c ∈ E, IsAlgebraic T⟮t⟯ c) {P : Finset ℚ} {ι κ : Type*} [Finite ι] [Finite κ]
    {Y : Matrix ι κ S.L} (hY : ∀ s i, Y s i ∈ E ⊔ S.sector a b P) :
    ∃ Γ : CurvePoint S a b T, Γ.t ∈ E ∧ Γ.z ∈ E ∧ ∀ s i,
      Y s i ∈ Subfield.closure (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪
        {Γ.t, Γ.z}) := by
  obtain ⟨Γ, htE, hzE, hΓ⟩ := exists_curvePoint_sup hT hTE hE ht htT halg
    (y := fun p : ι × κ => Y p.1 p.2) fun p => hY _ _
  exact ⟨Γ, htE, hzE, fun s i => hΓ (s, i)⟩

end System

end P0160
