module

public import Formalized.P0096.Facts
public import Mathlib.FieldTheory.LinearDisjoint

/-!
# P0096: linearly disjoint subfields

The relation `P0096.LinDisj F A L` for subfields of a field `Ω`: it is the relation
`IntermediateField.LinearDisjoint` of Mathlib (`P0096.linDisj_iff`), symmetric, and satisfies the
tower laws (L1) and (L2) of the paper on P0096.
-/

@[expose] public section

namespace P0096

variable {Ω Ω' : Type} [Field Ω] [Field Ω']

/-! ### Linear independence over a subfield -/

theorem linInd_iff {ι : Type*} [Fintype ι] (F : Subfield Ω) (v : ι → Ω) :
    LinearIndependent F v ↔
      ∀ g : ι → Ω, (∀ i, g i ∈ F) → ∑ i, g i * v i = 0 → ∀ i, g i = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg hs i
    have := h (fun i ↦ ⟨g i, hg i⟩) (by simpa [Subfield.smul_def] using hs) i
    simpa using congrArg Subtype.val this
  · intro h g hs i
    have := h (fun i ↦ g i) (fun i ↦ (g i).2) (by simpa [Subfield.smul_def] using hs) i
    exact Subtype.ext this

theorem linInd_mono {ι : Type*} {F L : Subfield Ω} (h : F ≤ L) {v : ι → Ω}
    (hv : LinearIndependent L v) : LinearIndependent F v := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hs i hi
  have := hv s (fun i ↦ ⟨g i, h (g i).2⟩) (by simpa [Subfield.smul_def] using hs) i hi
  exact Subtype.ext (by simpa using congrArg Subtype.val this)

/-- The passage from a base field `k` to its image in `Ω`. -/
theorem linInd_fieldRange {k ι : Type*} [Field k] [Algebra k Ω] {v : ι → Ω} {F : Subfield Ω}
    (hF : ∀ x, x ∈ F ↔ ∃ c : k, algebraMap k Ω c = x) :
    LinearIndependent F v ↔ LinearIndependent k v := by
  rw [linearIndependent_iff', linearIndependent_iff']
  constructor
  · intro h s g hs i hi
    simp only [Algebra.smul_def] at hs
    have := h s (fun i ↦ ⟨algebraMap k Ω (g i), (hF _).2 ⟨_, rfl⟩⟩)
      (by simpa only [Subfield.smul_def, smul_eq_mul] using hs) i hi
    exact (map_eq_zero (algebraMap k Ω)).1 (congrArg Subtype.val this)
  · intro h s g hs i hi
    choose c hc using fun i ↦ (hF (g i)).1 (g i).2
    simp only [Subfield.smul_def, smul_eq_mul] at hs
    have := h s c (by simpa only [Algebra.smul_def, hc] using hs) i hi
    refine Subtype.ext ?_
    rw [← hc i, this, map_zero, ZeroMemClass.coe_zero]

/-! ### Comparison with Mathlib -/

theorem linDisj_iff {k : Type*} [Field k] [Algebra k Ω] (A L : IntermediateField k Ω) :
    LinDisj (algebraMap k Ω).fieldRange A.toSubfield L.toSubfield ↔ A.LinearDisjoint L := by
  have hk : ∀ x, x ∈ (algebraMap k Ω).fieldRange ↔ ∃ c : k, algebraMap k Ω c = x := fun x ↦
    RingHom.mem_fieldRange
  have hL : ∀ x, x ∈ L.toSubfield ↔ ∃ c : L, algebraMap L Ω c = x := fun x ↦
    ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, by rintro ⟨c, rfl⟩; exact c.2⟩
  constructor
  · intro h
    refine IntermediateField.LinearDisjoint.of_basis_left (Module.Basis.ofVectorSpace k A) ?_
    have hb := (Module.Basis.ofVectorSpace k A).linearIndependent
    rw [linearIndependent_iff_linearIndepOn_finset]
    intro s
    change LinearIndependent L (fun i : s ↦ ((Module.Basis.ofVectorSpace k A i.1 : A) : Ω))
    have h1 : LinearIndependent k (fun i : Fin s.card ↦
        ((Module.Basis.ofVectorSpace k A (s.equivFin.symm i) : A) : Ω)) := by
      refine LinearIndependent.map' (hb.comp (fun i : Fin s.card ↦ (s.equivFin.symm i).1) ?_)
        A.val.toLinearMap (LinearMap.ker_eq_bot.2 A.val.injective)
      exact Subtype.val_injective.comp s.equivFin.symm.injective
    have h2 := (linInd_fieldRange hL).1
      (h _ _ (fun i ↦ (Module.Basis.ofVectorSpace k A (s.equivFin.symm i)).2)
        ((linInd_fieldRange hk).2 h1))
    have h3 := h2.comp s.equivFin s.equivFin.injective
    convert h3 using 1
    funext i
    simp
  · intro h n v hv hi
    have h1 : LinearIndependent k (fun i ↦ (⟨v i, hv i⟩ : A)) :=
      LinearIndependent.of_comp A.val.toLinearMap ((linInd_fieldRange hk).1 hi)
    exact (linInd_fieldRange hL).2 (h.linearIndependent_left h1)

theorem fieldRange_algebraMap_subfield (F : Subfield Ω) : (algebraMap F Ω).fieldRange = F :=
  F.fieldRange_subtype

theorem linDisj_iff' {F A L : Subfield Ω} (hA : F ≤ A) (hL : F ≤ L) :
    LinDisj F A L ↔ (Subfield.extendScalars hA).LinearDisjoint (Subfield.extendScalars hL) := by
  have := linDisj_iff (Subfield.extendScalars hA) (Subfield.extendScalars hL)
  rwa [fieldRange_algebraMap_subfield, Subfield.extendScalars_toSubfield,
    Subfield.extendScalars_toSubfield] at this

/-! ### Expansions -/

/-- Finitely many elements of `A` are linear combinations over `F` of elements of `A` that are
linearly independent over `F`. -/
theorem exists_basis_of_mem {F A : Subfield Ω} (hA : F ≤ A) {ι : Type*} [Finite ι] {x : ι → Ω}
    (hx : ∀ i, x i ∈ A) : ∃ (m : ℕ) (b : Fin m → Ω), (∀ k, b k ∈ A) ∧ LinearIndependent F b ∧
      ∃ g : ι → Fin m → Ω, (∀ i k, g i k ∈ F) ∧ ∀ i, x i = ∑ k, g i k * b k := by
  let S := Submodule.span F (Set.range x)
  have : FiniteDimensional F S := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let b := Module.finBasis F S
  have hS : ∀ y ∈ S, y ∈ A := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
    | zero => exact A.zero_mem
    | add y z _ _ hy hz => exact A.add_mem hy hz
    | smul c y _ hy => exact A.mul_mem (hA c.2) hy
  refine ⟨_, fun k ↦ (b k : Ω), fun k ↦ hS _ (b k).2,
    b.linearIndependent.map' S.subtype S.ker_subtype,
    fun i k ↦ (b.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ k : F), fun i k ↦ Subtype.prop _,
    fun i ↦ ?_⟩
  have h := congrArg S.subtype (b.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
  rw [map_sum] at h
  exact h.symm

/-- Finitely many elements of `F' ⊔ L` have a common denominator: after multiplication with it
they are sums of products of elements of `F'` and `L`. -/
theorem exists_common_denominator {F' L : Subfield Ω} {ι : Type*} [Fintype ι] {c : ι → Ω}
    (hc : ∀ i, c i ∈ F' ⊔ L) : ∃ z ∈ Subring.closure ((F' : Set Ω) ∪ L), z ≠ 0 ∧
      ∀ i, z * c i ∈ Subring.closure ((F' : Set Ω) ∪ L) := by
  classical
  have h1 : ∀ i, ∃ y ∈ Subring.closure ((F' : Set Ω) ∪ L),
      ∃ z ∈ Subring.closure ((F' : Set Ω) ∪ L), z ≠ 0 ∧ z * c i = y := by
    intro i
    have : c i ∈ Subfield.closure ((F' : Set Ω) ∪ L) := by
      rw [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq]
      exact hc i
    obtain ⟨y, hy, z, hz, h⟩ := Subfield.mem_closure_iff.1 this
    by_cases hz0 : z = 0
    · refine ⟨0, Subring.zero_mem _, 1, Subring.one_mem _, one_ne_zero, ?_⟩
      rw [← h, hz0]
      simp
    · exact ⟨y, hy, z, hz, hz0, by rw [← h]; field_simp⟩
  choose y hy z hz hz0 hzy using h1
  refine ⟨∏ i, z i, Subring.prod_mem _ fun i _ ↦ hz i, Finset.prod_ne_zero_iff.2 fun i _ ↦ hz0 i,
    fun i ↦ ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, hzy]
  exact Subring.mul_mem _ (Subring.prod_mem _ fun i _ ↦ hz i) (hy i)

/-- Finitely many sums of products of elements of `F'` and `L` are linear combinations over `F'`
of elements of `L` that are linearly independent over the smaller field `F`. -/
theorem exists_expansion {F F' L : Subfield Ω} (hF : F ≤ F') (hL : F ≤ L) {ι : Type*} [Finite ι]
    {y : ι → Ω} (hy : ∀ i, y i ∈ Subring.closure ((F' : Set Ω) ∪ L)) :
    ∃ (m : ℕ) (b : Fin m → Ω), (∀ k, b k ∈ L) ∧ LinearIndependent F b ∧
      ∃ g : ι → Fin m → Ω, (∀ i k, g i k ∈ F') ∧ ∀ i, y i = ∑ k, g i k * b k := by
  classical
  have hmul : ∀ x ∈ Submodule.span F' (L : Set Ω), ∀ y ∈ Submodule.span F' (L : Set Ω),
      x * y ∈ Submodule.span F' (L : Set Ω) := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (L.mul_mem hx hy)
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  have h1 : ∀ x ∈ Subring.closure ((F' : Set Ω) ∪ L), ∃ (T : Finset Ω) (g : Ω → Ω),
      (∀ t ∈ T, t ∈ L) ∧ (∀ t, g t ∈ F') ∧ x = ∑ t ∈ T, g t * t := by
    intro x hx
    have hx' : x ∈ Submodule.span F' (L : Set Ω) := by
      induction hx using Subring.closure_induction with
      | mem x hx =>
        rcases hx with hx | hx
        · have := Submodule.smul_mem (Submodule.span F' (L : Set Ω)) ⟨x, hx⟩
            (Submodule.subset_span L.one_mem)
          simpa [Subfield.smul_def] using this
        · exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | one => exact Submodule.subset_span L.one_mem
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | neg x _ hx => exact Submodule.neg_mem _ hx
      | mul x y _ _ hx hy => exact hmul x hx y hy
    obtain ⟨f, T, hT, -, rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.1 hx'
    exact ⟨T, fun t ↦ (f t : Ω), fun t ht ↦ hT ht, fun t ↦ (f t).2, by simp [Subfield.smul_def]⟩
  choose T g hT hg hgy using fun i ↦ h1 (y i) (hy i)
  have := Fintype.ofFinite ι
  let T' : Finset Ω := Finset.univ.biUnion T
  obtain ⟨m, b, hb, hbi, c, hc, hcb⟩ := exists_basis_of_mem (ι := T') hL (x := fun t ↦ t.1)
    (fun t ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 t.2
      exact hT i _ hi)
  have hsub : ∀ i, T i ⊆ T' := fun i ↦ Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
  refine ⟨m, b, hb, hbi, fun i k ↦ ∑ t ∈ (T i).attach, g i t.1 * c ⟨t.1, hsub i t.2⟩ k,
    fun i k ↦ F'.sum_mem fun t _ ↦ F'.mul_mem (hg i _) (hF (hc _ k)), fun i ↦ ?_⟩
  rw [hgy i, ← Finset.sum_attach]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← hcb ⟨t.1, hsub i t.2⟩]

/-! ### The laws -/

namespace LinDisj

variable {F A L A' L' F' : Subfield Ω}

theorem symm (h : LinDisj F A L) (hA : F ≤ A) (hL : F ≤ L) : LinDisj F L A :=
  (linDisj_iff' hL hA).2 ((linDisj_iff' hA hL).1 h).symm

theorem mono_left (h : LinDisj F A L) (hA : A' ≤ A) : LinDisj F A' L :=
  fun n v hv hi ↦ h n v (fun i ↦ hA (hv i)) hi

theorem mono_right (h : LinDisj F A L) (hL : L' ≤ L) : LinDisj F A L' :=
  fun n v hv hi ↦ linInd_mono hL (h n v hv hi)

theorem refl_right (F A : Subfield Ω) : LinDisj F A F := fun _ _ _ hi ↦ hi

theorem refl_left (F L : Subfield Ω) (h : F ≤ L) : LinDisj F F L :=
  (refl_right F L).symm h le_rfl

/-- The law (L1) of the paper, with the new base field inside `A`. -/
theorem base (h : LinDisj F A L) (hF : F ≤ F') (hF' : F' ≤ A) (hL : F ≤ L) :
    LinDisj F' A (F' ⊔ L) := by
  intro n v hv hi
  rw [linInd_iff] at hi ⊢
  intro c hc hs
  obtain ⟨z, hz, hz0, hzc⟩ := exists_common_denominator hc
  obtain ⟨m, b, hb, hbi, g, hg, hgc⟩ := exists_expansion hF hL hzc
  have h1 := (linInd_iff A b).1 (h.symm (hF.trans hF') hL m b hb hbi)
    (fun k ↦ ∑ i, g i k * v i)
    (fun k ↦ A.sum_mem fun i _ ↦ A.mul_mem (hF' (hg i k)) (hv i)) (by
      have : ∑ i, (z * c i) * v i = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hs, mul_zero]
      simp_rw [hgc, Finset.sum_mul] at this
      rw [Finset.sum_comm] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
  intro i
  have h2 : ∀ k, g i k = 0 := fun k ↦ hi (fun i ↦ g i k) (fun i ↦ hg i k) (h1 k) i
  have h3 : z * c i = 0 := by rw [hgc]; simp [h2]
  exact (mul_eq_zero.1 h3).resolve_left hz0

/-- The law (L1) of the paper. -/
theorem base_right (h : LinDisj F A L) (hF : F ≤ F') (hF' : F' ≤ L) (hA : F ≤ A) :
    LinDisj F' (F' ⊔ A) L :=
  ((h.symm hA (hF.trans hF')).base hF hF' hA).symm hF' le_sup_left

/-- The law (L2) of the paper. -/
theorem trans_right (h : LinDisj F A L') (h' : LinDisj L' (L' ⊔ A) L) : LinDisj F A L :=
  fun n v hv hi ↦ h' n v (fun i ↦ (le_sup_right : A ≤ L' ⊔ A) (hv i)) (h n v hv hi)

/-- The law (L2) of the paper, with the intermediate field on the other side. -/
theorem trans_left (h : LinDisj F A' L) (h' : LinDisj A' A (A' ⊔ L)) (hF : F ≤ A') (hA : A' ≤ A)
    (hL : F ≤ L) : LinDisj F A L :=
  ((h.symm hF hL).trans_right (h'.symm hA le_sup_left)).symm hL (hF.trans hA)

theorem mem_of_mem (h : LinDisj F A L) {x : Ω} (hx : x ∈ A) (hx' : x ∈ L) : x ∈ F := by
  by_contra hF
  have h1 : LinearIndependent F ![1, x] := by
    rw [linInd_iff]
    intro g hg hs
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hs
    have h1 : g 1 = 0 := by
      by_contra h1
      refine hF ?_
      have : x = -(g 0 / g 1) := by field_simp; linear_combination hs
      rw [this]
      exact F.neg_mem (F.div_mem (hg 0) (hg 1))
    have h0 : g 0 = 0 := by simpa [h1] using hs
    intro i
    fin_cases i <;> assumption
  have h2 := (linInd_iff L _).1 (h 2 _ (fun i ↦ by fin_cases i <;> simp [hx, A.one_mem]) h1)
    ![x, -1] (fun i ↦ by fin_cases i <;> simp [hx']) (by simp) 1
  simp at h2

theorem inf_le (h : LinDisj F A L) : A ⊓ L ≤ F := fun _ hx ↦ h.mem_of_mem hx.1 hx.2

theorem map (h : LinDisj F A L) (j : Ω →+* Ω') : LinDisj (F.map j) (A.map j) (L.map j) := by
  intro n v hv hi
  choose a ha hav using fun i ↦ Subfield.mem_map.1 (hv i)
  have h1 : LinearIndependent F a := by
    rw [linInd_iff] at hi ⊢
    intro g hg hs i
    have := hi (fun i ↦ j (g i)) (fun i ↦ ⟨g i, hg i, rfl⟩) (by
      simpa [hav] using congrArg j hs) i
    exact (map_eq_zero j).1 this
  have h2 := (linInd_iff L _).1 (h n a ha h1)
  rw [linInd_iff]
  intro g hg hs i
  choose b hb hbg using fun i ↦ Subfield.mem_map.1 (hg i)
  have := h2 b hb (j.injective (by simpa [hbg, hav] using hs)) i
  rw [← hbg, this, map_zero]

end LinDisj

end P0096
