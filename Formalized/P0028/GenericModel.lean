module

public import Formalized.P0028.GenericPair

/-!
# P0028: the model at a generic point

Let `x` be a point of the space of generic extensions of `K`, and let `M` with the elements `v a` be
a model at `x`. Then `M` is an elementary extension of `K` (`P0028.GenericSpace.embedding`). The
values of the small terms form an elementary submodel `P0028.GenericSpace.smallModel` of `M`. It
contains `K₀` as a cofinal submodel, and it contains no other elements of `K`.

If the point `x` has the properties of the file `Formalized.P0028.GenericPair`, then the small
submodel is an initial segment of `M`, it does not code `S`, and the pair of the small submodel and
`K₀` is an elementary submodel of the pair of `M` and `K`
(`P0028.GenericSpace.exists_pairEmbedding`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Topology

namespace P0028

namespace GenericSpace

/-! ### Initial segments -/

section Order

variable {X Y : Type} [LinearOrder X] [LinearOrder Y] {f : X → Y} {a : X}

/-- If the image of a strictly increasing map `f` contains all elements below `f a`, then `f` maps
the elements below `a` onto the elements below `f a`. -/
theorem image_Iio_eq (hf : StrictMono f) (h : ∀ y < f a, y ∈ Set.range f) :
    f '' Set.Iio a = Set.Iio (f a) := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact hf hz
  · obtain ⟨z, rfl⟩ := h y hy
    exact ⟨z, hf.lt_iff_lt.1 hy, rfl⟩

/-- In this situation there are as many elements below `f a` as below `a`. -/
theorem ncard_Iio_eq (hf : StrictMono f) (h : ∀ y < f a, y ∈ Set.range f) :
    (Set.Iio (f a)).ncard = (Set.Iio a).ncard := by
  rw [← image_Iio_eq hf h, Set.ncard_image_of_injective _ hf.injective]

/-- If the image of `a` under a strictly increasing map is standard, then `a` is standard. -/
theorem isStandard_of_map (hf : StrictMono f) (h : IsStandard (f a)) : IsStandard a :=
  .of_finite_image (h.subset (Set.image_subset_iff.2 fun _ hy => hf hy)) hf.injective.injOn

/-- If the image of a strictly increasing map `f` contains all elements below `f a`, and if `a` is
standard, then `f a` is standard. -/
theorem isStandard_map (hf : StrictMono f) (h : ∀ y < f a, y ∈ Set.range f) (ha : IsStandard a) :
    IsStandard (f a) := by
  rw [IsStandard, ← image_Iio_eq hf h]
  exact ha.image f

end Order

/-! ### Inequalities between terms -/

section Realize

variable {L : Language.{0, 0}} [L.IsOrdered] {V M : Type} [L.Structure M] [LinearOrder M]
  [L.OrderedStructure M] (t s : L.Term V) (w : V → M)

theorem realize_lt : Formula.Realize (Term.lt (t.relabel Sum.inl) (s.relabel Sum.inl) :
    L.BoundedFormula V 0) w ↔ t.realize w < s.realize w := by
  simp [Formula.Realize]

theorem realize_le : Formula.Realize (Term.le (t.relabel Sum.inl) (s.relabel Sum.inl) :
    L.BoundedFormula V 0) w ↔ t.realize w ≤ s.realize w := by
  simp [Formula.Realize]

end Realize

/-! ### The extension of `K` -/

variable {L : Language.{0, 0}} [L.IsOrdered] {T : L.Theory} {app : L.Functions 2}
  {β : L.Term (Fin 2)} {K : Type} [L.Structure K] [LinearOrder K] [L.OrderedStructure K]
  {K₀ : L.Substructure K} {x : GenericSpace app β K} {M : Type} [L.Structure M]
  {v : K ⊕ Index K → M}

/-- The model that belongs to a point is an elementary extension of `K`. -/
def embedding (hv : IsModelAt x v) : K ↪ₑ[L] M where
  toFun k := v (Sum.inl k)
  map_formula' n φ w := by
    have h := hv.realize_iff (φ.relabel (Sum.inl ∘ w))
    simp only [mem_basicOpen, Formula.realize_relabel, ← Function.comp_assoc, Sum.elim_comp_inl,
      Function.id_comp, eventually_const] at h
    exact h

variable [LinearOrder M] [L.OrderedStructure M]

theorem strictMono_inl (hv : IsModelAt x v) : StrictMono fun k => v (Sum.inl k) :=
  HomClass.strictMono (embedding hv)

/-- Every element of the extension below a standard element of `K` is an element of `K`. -/
theorem exists_eq_of_lt_of_isStandard (hv : IsModelAt x v) {k : K} (hk : IsStandard k) {a : M}
    (ha : a < v (Sum.inl k)) : ∃ k', v (Sum.inl k') = a := by
  obtain ⟨t, rfl⟩ := hv.exists_realize_eq a
  by_contra! hne
  have h₁ : x ∈ basicOpen (Term.lt (t.relabel Sum.inl) ((Term.var (Sum.inl k)).relabel Sum.inl) :
      L.BoundedFormula (K ⊕ Index K) 0) := (hv.realize_iff _).1 ((realize_lt _ _ _).2 ha)
  have h₂ : ∀ k' ∈ hk.toFinset, x ∈ basicOpen (∼(t.equal (Term.var (Sum.inl k')))) :=
    fun k' _ => (hv.realize_iff _).1 (by simpa using (hne k').symm)
  obtain ⟨d, hd, hd'⟩ := (h₁.and ((eventually_all_finset _).2 h₂)).exists
  have hlt : t.realize (Sum.elim id d) < k := (realize_lt _ _ _).1 hd
  have h₃ := hd' (t.realize (Sum.elim id d)) (hk.mem_toFinset.2 hlt)
  simp at h₃

/-- The new element with the index `(b,e)` covers the elements of `K` below `b`: every such element
is an entry of the new element at a place `j < e`. -/
theorem exists_ap_eq (hv : IsModelAt x v) (i : Index K) {k : K} (hk : k < i.1.1) :
    ∃ j < v (Sum.inl i.1.2), ap app (v (Sum.inr i)) j = v (Sum.inl k) := by
  let p : L.Formula (K ⊕ Index K) := BoundedFormula.ex
    (Term.lt (&0) (Term.var (Sum.inl (Sum.inl i.1.2))) ⊓
      (app.apply₂ (Term.var (Sum.inl (Sum.inr i))) (&0)).bdEqual (Term.var (Sum.inl (Sum.inl k))))
  have h (N : Type) [L.Structure N] [LinearOrder N] [L.OrderedStructure N] (w : K ⊕ Index K → N) :
      p.Realize w ↔ ∃ j < w (Sum.inl i.1.2), ap app (w (Sum.inr i)) j = w (Sum.inl k) := by
    simp [p, Formula.Realize, Fin.snoc]
  have hx : x ∈ basicOpen p := (x.eventually_isSolution fun _ => {k}).mono fun d hd =>
    (h K _).2 (hd.exists_ap i (Finset.mem_singleton_self k) hk)
  exact (h M v).1 ((hv.realize_iff p).2 hx)

/-! ### The small submodel -/

variable (K₀ v) in
/-- The submodel that consists of the values of all small terms. -/
def smallModel : L.Substructure M :=
  Substructure.closure L (Set.range fun a : SmallVar K₀ => v (a.map Subtype.val Subtype.val))

omit [L.IsOrdered] [L.OrderedStructure K] [LinearOrder M] [L.OrderedStructure M] in
theorem mem_smallModel {a : M} :
    a ∈ smallModel K₀ v ↔ ∃ s : L.Term (SmallVar K₀), (ofSmall s).realize v = a := by
  refine ⟨fun ha => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := Substructure.mem_closure_iff_exists_term.1 ha
    refine ⟨t.relabel fun i => i.2.choose, ?_⟩
    rw [ofSmall, Term.realize_relabel, Term.realize_relabel]
    exact congrArg t.realize (funext fun i => i.2.choose_spec)
  · rintro ⟨s, rfl⟩
    rw [ofSmall, Term.realize_relabel]
    exact s.realize_mem _ fun i => Substructure.subset_closure ⟨i, rfl⟩

omit [L.IsOrdered] [L.OrderedStructure K] [LinearOrder M] [L.OrderedStructure M] in
theorem inl_mem_smallModel {k : K} (hk : k ∈ K₀) : v (Sum.inl k) ∈ smallModel K₀ v :=
  Substructure.subset_closure ⟨Sum.inl ⟨k, hk⟩, rfl⟩

/-- Lemma 6.2 of the paper: the submodel `K₀` is cofinal in the small submodel. -/
theorem exists_lt_of_mem_smallModel {hT : IsArithmetic T app} [K ⊨ T] (hK : IsHomogeneousPair K K₀)
    {x : GenericSpace app hT.bound K} (hv : IsModelAt x v) {a : M} (ha : a ∈ smallModel K₀ v) :
    ∃ m ∈ K₀, a < v (Sum.inl m) := by
  obtain ⟨s, rfl⟩ := mem_smallModel.1 ha
  obtain ⟨m, hm, h⟩ := hT.exists_forall_realize_lt hK s
  have h₁ : x ∈ basicOpen (Term.lt ((ofSmall s).relabel Sum.inl)
      ((Term.var (Sum.inl m)).relabel Sum.inl) : L.BoundedFormula (K ⊕ Index K) 0) := by
    refine (x.eventually_isSolution fun _ => ∅).mono fun d hd => (realize_lt _ _ _).2 ?_
    rw [ofSmall, Term.realize_relabel, Sum.elim_comp_map]
    exact h d hd.lt_bound
  exact ⟨m, hm, (realize_lt _ _ _).1 ((hv.realize_iff _).2 h₁)⟩

/-- If the point has the property of `eventually_residual_initial`, then the small submodel is an
initial segment. -/
theorem mem_smallModel_of_le {hT : IsArithmetic T app} [K ⊨ T] (hK : IsHomogeneousPair K K₀)
    {x : GenericSpace app hT.bound K} (hv : IsModelAt x v)
    (hx : ∀ (t : L.Term (K ⊕ Index K)) (m : K₀), ∃ s : L.Term (SmallVar K₀), x ∈ basicOpen
      ((Term.lt (t.relabel Sum.inl) ((Term.var (Sum.inl (m : K))).relabel Sum.inl) :
        L.BoundedFormula (K ⊕ Index K) 0).imp (t.equal (ofSmall s))))
    {a b : M} (ha : a ∈ smallModel K₀ v) (hba : b ≤ a) : b ∈ smallModel K₀ v := by
  obtain ⟨m, hm, ham⟩ := exists_lt_of_mem_smallModel hK hv ha
  obtain ⟨t, rfl⟩ := hv.exists_realize_eq b
  obtain ⟨s, hs⟩ := hx t ⟨m, hm⟩
  have h₁ := (hv.realize_iff _).2 hs ((realize_lt _ _ _).2 (hba.trans_lt ham))
  exact mem_smallModel.2 ⟨s, (Formula.realize_equal.1 h₁).symm⟩

/-- Lemma 6.2 of the paper: the elements of `K` in the small submodel are the elements of `K₀`. -/
theorem inl_mem_smallModel_iff {hT : IsArithmetic T app} [K ⊨ T] (hK : IsHomogeneousPair K K₀)
    {x : GenericSpace app hT.bound K} (hv : IsModelAt x v) {k : K} :
    v (Sum.inl k) ∈ smallModel K₀ v ↔ k ∈ K₀ := by
  refine ⟨fun h => ?_, inl_mem_smallModel⟩
  obtain ⟨m, hm, hkm⟩ := exists_lt_of_mem_smallModel hK hv h
  exact hK.isLowerSet ((strictMono_inl hv).lt_iff_lt.1 hkm).le hm

/-- The submodel `K₀` of `K` as a submodel of the small submodel. -/
def smallBase (hv : IsModelAt x v) : L.Substructure (smallModel K₀ v) :=
  (K₀.map (embedding hv).toHom).comap (smallModel K₀ v).subtype.toHom

omit [L.IsOrdered] [L.OrderedStructure K] [L.OrderedStructure M] in
/-- The order of the small submodel is the order of the extension. If the small submodel is an
initial segment, then an element of it has the same elements below it in both models. -/
theorem isStandard_and_ncard_smallModel
    (hinit : ∀ a ∈ smallModel K₀ v, ∀ b ≤ a, b ∈ smallModel K₀ v) (a : smallModel K₀ v) :
    (IsStandard a ↔ IsStandard (a : M)) ∧ (Set.Iio (a : M)).ncard = (Set.Iio a).ncard := by
  have hf : StrictMono (Subtype.val : smallModel K₀ v → M) := fun _ _ h => h
  have h : ∀ y < (a : M), y ∈ Set.range (Subtype.val : smallModel K₀ v → M) :=
    fun y hy => ⟨⟨y, hinit a a.2 y hy.le⟩, rfl⟩
  exact ⟨⟨isStandard_map hf h, isStandard_of_map hf⟩, ncard_Iio_eq hf h⟩

/-- A standard element of `K` has the same elements below it in `K` and in the extension. -/
theorem isStandard_and_ncard_inl (hv : IsModelAt x v) {k : K} (hk : IsStandard k) :
    IsStandard (v (Sum.inl k)) ∧ (Set.Iio (v (Sum.inl k))).ncard = (Set.Iio k).ncard := by
  have h : ∀ y < v (Sum.inl k), y ∈ Set.range fun k => v (Sum.inl k) :=
    fun y hy => exists_eq_of_lt_of_isStandard hv hk hy
  exact ⟨isStandard_map (f := fun k => v (Sum.inl k)) (strictMono_inl hv) h hk,
    ncard_Iio_eq (f := fun k => v (Sum.inl k)) (strictMono_inl hv) h⟩

/-- If the point has the property of `eventually_residual_not_codes`, then the small submodel does
not code `S`. -/
theorem not_codes_smallModel {hT : IsArithmetic T app} [K ⊨ T] (hK : IsHomogeneousPair K K₀)
    {x : GenericSpace app hT.bound K} (hv : IsModelAt x v) [M ⊨ T]
    (hinit : ∀ a ∈ smallModel K₀ v, ∀ b ≤ a, b ∈ smallModel K₀ v) {S : Set ℕ}
    (hx : ∀ δ : L.Formula ((K ⊕ Index K) ⊕ Unit), ∃ k : K, IsStandard k ∧
      ¬ (x ∈ basicOpen (δ.relabel (Sum.elim id fun _ => Sum.inl k)) ↔ (Set.Iio k).ncard ∈ S)) :
    ¬ Codes L (smallModel K₀ v) S := by
  rintro ⟨D, hD, hDS⟩
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hD
  choose s hs using fun a : smallModel K₀ v => mem_smallModel.1 a.2
  let τ : (↥(Set.univ : Set (smallModel K₀ v)) ⊕ Fin 1) → L.Term ((K ⊕ Index K) ⊕ Unit) :=
    Sum.elim (fun a => (ofSmall (s a)).relabel Sum.inl) fun _ => Term.var (Sum.inr ())
  obtain ⟨k, hk, h⟩ := hx (BoundedFormula.subst φ τ)
  obtain ⟨e, he, hes⟩ := hK.exists_nonstandard
  have hkK : k ∈ K₀ :=
    hK.isLowerSet (le_of_not_ge fun hek => hes (hk.subset (Set.Iio_subset_Iio hek))) he
  let a : smallModel K₀ v := ⟨v (Sum.inl k), inl_mem_smallModel hkK⟩
  have h₁ := isStandard_and_ncard_smallModel hinit a
  have h₂ := isStandard_and_ncard_inl hv hk
  have h₃ := hDS a (h₁.1.2 h₂.1)
  rw [← h₁.2, h₂.2] at h₃
  refine h (Iff.trans ?_ h₃)
  refine Iff.trans ?_ (Set.ext_iff.1 hφ fun _ => a).symm
  let A : L.ElementarySubstructure M := ⟨smallModel K₀ v, isElementary_of_isArithmetic hT _⟩
  refine Iff.trans ?_ (A.subtype.map_formula φ (Sum.elim (↑) fun _ => a))
  rw [← hv.realize_iff, Formula.realize_relabel]
  refine BoundedFormula.realize_subst.trans (iff_of_eq (congrArg (BoundedFormula.Realize φ · _) ?_))
  refine funext fun c => ?_
  rcases c with c | c
  · simp only [τ, Sum.elim_inl, Term.realize_relabel]
    exact hs c
  · rfl

theorem mem_smallBase {hT : IsArithmetic T app} [K ⊨ T] (hK : IsHomogeneousPair K K₀)
    {x : GenericSpace app hT.bound K} (hv : IsModelAt x v) {a : smallModel K₀ v} :
    a ∈ smallBase hv ↔ (a : M) ∈ Set.range fun k => v (Sum.inl k) := by
  constructor
  · rintro ⟨k, -, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h : v (Sum.inl k) = a⟩
    exact ⟨k, (inl_mem_smallModel_iff hK hv).1 (h ▸ a.2), h⟩

/-- If the point has the property of `eventually_residual_exists_small`, then the pair of the small
submodel and `K₀` is an elementary submodel of the pair of `M` and `K`. -/
theorem exists_pairEmbedding {hT : IsArithmetic T app} [K ⊨ T] (hK : IsHomogeneousPair K K₀)
    {x : GenericSpace app hT.bound K} (hv : IsModelAt x v)
    (hx : ∀ (n : ℕ) (φ : (pairLang L).BoundedFormula Empty (n + 1))
      (s : Fin n → L.Term (SmallVar K₀)) (t : L.Term (K ⊕ Index K)),
      x ∈ truthSet φ (Fin.snoc (fun i => ofSmall (s i)) t) →
        ∃ t' : L.Term (SmallVar K₀),
          x ∈ truthSet φ (Fin.snoc (fun i => ofSmall (s i)) (ofSmall t'))) :
    ∃ f : @ElementaryEmbedding (pairLang L) (smallModel K₀ v) M
      (pairStructure (smallBase (K₀ := K₀) hv : Set (smallModel K₀ v)))
      (pairStructure (Set.range fun k => v (Sum.inl k))), ∀ a, f a = a := by
  let _ := pairStructure (L := L) (smallBase (K₀ := K₀) hv : Set (smallModel K₀ v))
  let _ := pairStructure (L := L) (Set.range fun k => v (Sum.inl k))
  let g : smallModel K₀ v ↪[pairLang L] M :=
    { toFun := fun a => a
      inj' := Subtype.val_injective
      map_fun' := fun {n} f xs => match f with
        | Sum.inl f => rfl
      map_rel' := fun {n} r xs => match n, r, xs with
        | _, Sum.inl r, _ => Iff.rfl
        | _, Sum.inr PredicateRel.mem, _ => (mem_smallBase hK hv).symm }
  refine ⟨g.toElementaryEmbedding fun n φ xs a ha => ?_, fun a => rfl⟩
  choose s hs using fun i => mem_smallModel.1 (xs i).2
  have hsnoc (t : L.Term (K ⊕ Index K)) : (fun i => Term.realize v
      ((Fin.snoc (fun i => ofSmall (s i)) t : Fin (n + 1) → L.Term (K ⊕ Index K)) i)) =
        Fin.snoc (g ∘ xs) (t.realize v) := by
    refine funext fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp only [Fin.snoc_castSucc]
      exact hs i
  obtain ⟨t, rfl⟩ := hv.exists_realize_eq a
  rw [← hsnoc] at ha
  obtain ⟨t', ht'⟩ := hx n φ s t ((realize_iff_mem_truthSet hv φ _).1 ha)
  refine ⟨⟨(ofSmall t').realize v, mem_smallModel.2 ⟨t', rfl⟩⟩, ?_⟩
  have h₁ := (realize_iff_mem_truthSet hv φ _).2 ht'
  rwa [hsnoc] at h₁

end GenericSpace

end P0028
