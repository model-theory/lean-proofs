module

public import Formalized.P0038.GenericClosure
public import Formalized.P0038.HomogeneousSubmodel
import Formalized.Common.Monster.Cardinality
import Mathlib.Data.Finset.Max

/-!
# P0038: from one non-classical group to non-classical groups in all infinite cardinalities

Let `G` be a group that is not abelian, with a pregeometry of infinite dimension that has property
(H), for example a non-classical group. This file proves that for every infinite cardinal `κ` there
is a non-classical group of cardinality `κ` that is elementarily equivalent to `G`. If `κ` is at
least the cardinality of `G`, then it is an elementary extension of `G`
(`P0038.IsHomogeneousPregeometry.exists_isNonclassical`). This is Remark 2.7 of the paper.

In this file `G` is a hypothesis. That there is such a group is Theorem 1.2 of the paper. It is
proved for a countable group in `Formalized.P0038.Group.Main`, and for all infinite cardinalities,
with the help of this file, in `Formalized.P0038`.

If `κ ^ lam ≤ κ` for an infinite cardinal `lam`, then this group can be chosen `lam⁺`-saturated and
strongly `lam⁺`-homogeneous (`P0038.IsHomogeneousPregeometry.exists_isNonclassical_isMonster`). The
paper says this for every regular uncountable cardinal `ν` with `κ ^ (<ν) = κ`. Here it is proved
only for the successor cardinals `ν = lam⁺`. So some regular groups are themselves non-classical
(`P0038.IsHomogeneousPregeometry.exists_isNonclassical_isRegularGroup`).

In particular, one non-classical group of any cardinality gives a countable one, and so it gives a
quasi-minimal group that is not abelian
(`P0038.IsHomogeneousPregeometry.exists_elementarilyEquivalent_isQuasiMinimal`). For this it is not
needed that the automorphisms in property (H) preserve the closure operator.

*The proof.* Let `C` be an elementary extension of `G` that is `κ`-saturated and strongly
`κ`-homogeneous, with the generic type `p`. There is a sequence of length `κ` in `C` such that every
element realizes the restriction of `p` to the set of the elements before it. This is an independent
set for the closure operator `cl_p` of `P0038.genericClosure`. It is contained in an elementary
submodel `N` of cardinality `κ` in which two finite tuples with the same type are conjugate under an
automorphism of `C` that maps `N` onto `N`
(`P0038.exists_elementarySubstructure_forall_exists_equiv`). Two elements outside of the closure of
a finite set `A` have the same type over `A`. So `N`, with the restriction of `cl_p`, is a
non-classical group. For the saturated groups one takes a saturated elementary extension of `N` of
the same cardinality (`FirstOrder.Language.exists_isMonster_mk_le`). A basis of `N` remains
independent there.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Set
open scoped Cardinal

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Closure operators on a subset -/

section Comap

variable {α : Type u} {β : Type v}

/-- The restriction of a closure operator on `β` along a map `j : α → β`: an element `x` is in the
closure of `A` if `j x` is in the closure of the image of `A`. -/
def comapClosure (cl : ClosureOperator (Set β)) (j : α → β) : ClosureOperator (Set α) :=
  ClosureOperator.mk' (fun A => j ⁻¹' cl (j '' A))
    (fun _ _ hAB => preimage_mono (cl.monotone (image_mono hAB)))
    (fun A _ hx => cl.le_closure (j '' A) (mem_image_of_mem j hx))
    fun _ => preimage_mono (cl.closure_min (image_preimage_subset j _) (cl.isClosed_closure _))

variable {cl : ClosureOperator (Set β)} {j : α → β}

theorem mem_comapClosure {A : Set α} {x : α} : x ∈ comapClosure cl j A ↔ j x ∈ cl (j '' A) :=
  Iff.rfl

theorem isPregeometry_comapClosure (hcl : cl.IsPregeometry) :
    (comapClosure cl j).IsPregeometry := by
  constructor
  · intro A x hx
    obtain ⟨B, hBA, hB, hxB⟩ := hcl.isFinitary _ hx
    exact (exists_subset_image_finite_and (p := fun B => j x ∈ cl B)).1 ⟨B, hBA, hB, hxB⟩
  · intro A x y hxy
    obtain ⟨hx, hxA⟩ := hxy
    rw [mem_comapClosure, image_union, image_singleton] at hx ⊢
    exact hcl.hasSteinitzExchange _ ⟨hx, hxA⟩

theorem isIndependentOver_comapClosure (hj : Function.Injective j) {I : Set α}
    (hI : cl.IsIndependentOver ∅ (j '' I)) : (comapClosure cl j).IsIndependentOver ∅ I := by
  intro x hx hx'
  refine hI (j x) (mem_image_of_mem j hx) ?_
  rwa [mem_comapClosure, image_union, image_empty, image_sdiff hj, image_singleton] at hx'

/-- A sequence is independent if no element is in the closure of the elements before it. -/
theorem isIndependentOver_range {W : Type w} [LinearOrder W] (hcl : cl.IsPregeometry) {c : W → β}
    (hc : ∀ a, c a ∉ cl (c '' Iio a)) :
    Function.Injective c ∧ cl.IsIndependentOver ∅ (range c) := by
  classical
  have hlt {a b : W} (hab : a < b) : c a ≠ c b := fun h =>
    hc b (h ▸ cl.le_closure _ (mem_image_of_mem c hab))
  refine ⟨fun a b hab => ?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    exacts [hlt h hab, hlt h hab.symm]
  · have key (s : Finset W) : cl.IsIndependentOver ∅ (c '' s) := by
      induction s using Finset.induction_on_max with
      | empty =>
        rw [Finset.coe_empty, image_empty]
        exact cl.isIndependentOver_empty ∅
      | insert a s hs ih =>
        rw [Finset.coe_insert, image_insert_eq]
        refine ih.insert hcl.hasSteinitzExchange fun ha => hc a (cl.monotone ?_ ha)
        rw [empty_union]
        exact image_mono fun b hb => hs b hb
    refine hcl.isFinitary.isIndependentOver_iff_finite.2 fun J hJ hJf => ?_
    rw [← image_univ] at hJ
    obtain ⟨s, -, hs, rfl⟩ := exists_subset_image_finite_and.1 ⟨J, hJ, hJf, rfl⟩
    have := key hs.toFinset
    rwa [hs.coe_toFinset] at this

end Comap

/-! ### Long sequences of realizations -/

/-- Let `p` be a global type over the `κ`-saturated group `C`, and let `W` be a well-order in which
every element has fewer than `κ` predecessors. Then there is a sequence `c` indexed by `W` such that
every `c a` realizes the restriction of `p` to the set of the elements before it. -/
theorem exists_forall_realizes {C : Type w} [Group C] {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hC : Language.group.IsSaturated κ C) (p : Language.group.GlobalType C Unit) {W : Type w}
    [LinearOrder W] [WellFoundedLT W] (hW : ∀ a : W, #(Iio a) < κ) :
    ∃ c : W → C, ∀ a, p.Realizes (c '' Iio a) fun _ => c a := by
  classical
  have hex (A : Set C) (hA : #A < κ) : ∃ x : C, p.Realizes A fun _ => x := by
    obtain ⟨x, hx⟩ := GlobalType.exists_realizes hC hκ
      (by simpa using Cardinal.one_lt_aleph0.trans_le hκ) hA p
    exact ⟨x (), hx⟩
  let g (A : Set C) : C := if hA : #A < κ then (hex A hA).choose else 1
  have hg {A : Set C} (hA : #A < κ) : p.Realizes A fun _ => g A := by
    simp only [g, hA, dite_true]
    exact (hex A hA).choose_spec
  let c : W → C := wellFounded_lt.fix fun a ih => g {x | ∃ b, ∃ hb : b < a, x = ih b hb}
  have hc (a : W) : c a = g (c '' Iio a) := by
    refine (wellFounded_lt.fix_eq _ a).trans (congrArg g ?_)
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, rfl⟩
  refine ⟨c, fun a => ?_⟩
  have := hg (Cardinal.mk_image_le.trans_lt (hW a) : #(c '' Iio a) < κ)
  rwa [← hc a] at this

/-! ### Elementary submodels of groups -/

/-- The universe of an elementary submodel of a group is a group, and the inclusion is an elementary
embedding. -/
theorem exists_group_elementaryEmbedding {C : Type w} [Group C]
    (N : Language.group.ElementarySubstructure C) :
    ∃ (_ : Group N) (j : N ↪ₑ[Language.group] C), ∀ x : N, j x = x := by
  obtain ⟨g, hg⟩ := exists_structureOfGroup_eq (inferInstance : Language.group.Structure N)
    ((N.theory_model_iff _).2 (TauCeti.Group.model_group C))
  refine ⟨g, ?_⟩
  rw [hg]
  exact ⟨N.subtype, fun _ => rfl⟩

/-- Let `j : N → C` be an elementary embedding of groups. An automorphism of `C` that maps the image
of `N` onto itself gives an automorphism of the group `N`. -/
theorem exists_mulEquiv {N : Type u} {C : Type w} [Group N] [Group C]
    (j : N ↪ₑ[Language.group] C) (σ : C ≃[Language.group] C)
    (hσ : ∀ x, σ x ∈ range j ↔ x ∈ range j) : ∃ τ : N ≃* N, ∀ x, j (τ x) = σ (j x) := by
  choose t ht using fun x : N => (hσ (j x)).2 (mem_range_self x)
  have hinj : Function.Injective t := fun x y hxy =>
    j.injective (σ.injective ((ht x).symm.trans ((congrArg j hxy).trans (ht y))))
  have hsurj : Function.Surjective t := by
    intro y
    obtain ⟨x, hx⟩ : σ.symm (j y) ∈ range j := by
      rw [← hσ, σ.apply_symm_apply]
      exact mem_range_self y
    refine ⟨x, j.injective ?_⟩
    rw [ht, hx, σ.apply_symm_apply]
  have hmul (x y : N) : t (x * y) = t x * t y := by
    refine j.injective ?_
    rw [ht, map_mul_of_elementaryEmbedding, map_mul_of_elementaryEmbedding, ht, ht]
    exact map_mul_of_elementaryEmbedding σ.toElementaryEmbedding _ _
  exact ⟨MulEquiv.mk' (Equiv.ofBijective t ⟨hinj, hsurj⟩) hmul, ht⟩

/-- If a group has an elementary extension that is not abelian, then it is not abelian. -/
theorem exists_mul_ne_mul_of_elementaryEmbedding {N : Type u} {C : Type w} [Group N] [Group C]
    (j : N ↪ₑ[Language.group] C) (hC : ∃ a b : C, a * b ≠ b * a) :
    ∃ a b : N, a * b ≠ b * a := by
  by_contra! hN
  obtain ⟨a, b, hab⟩ := hC
  refine hab ?_
  have := forall_realize j (χ := (Term.equal (Term.var false * Term.var true)
    (Term.var true * Term.var false) : Language.group.Formula Bool)) (fun v => by
      rw [Formula.realize_equal, TauCeti.Group.realize_mul, TauCeti.Group.realize_mul]
      exact hN _ _) fun i => if i then b else a
  rw [Formula.realize_equal, TauCeti.Group.realize_mul, TauCeti.Group.realize_mul] at this
  exact this

instance : Countable Language.group.Symbols := by
  have h₁ : Countable (Σ n, Language.group.Functions n) := by
    refine Function.Injective.countable (f := Sigma.fst) ?_
    rintro ⟨_, f⟩ ⟨_, g⟩ (rfl : _ = _)
    cases f <;> cases g <;> rfl
  have h₂ : IsEmpty (Σ n, Language.group.Relations n) := ⟨fun r => Empty.elim r.2⟩
  exact inferInstanceAs (Countable ((Σ n, Language.group.Functions n) ⊕ _))

/-! ### Non-classical groups in all infinite cardinalities -/

/-- **An elementary submodel that is a non-classical group.** Let `C` be an elementary extension of
a group `G` with a homogeneous pregeometry, and let `C` be not abelian. Let `N` be an infinite
elementary submodel of `C` with an independent subset of the same cardinality, where `C` has the
closure operator of the generic type. Suppose that any two finite tuples in `N` with the same type
are conjugate under an automorphism of `C` that maps `N` onto `N`. Then `N` is a non-classical
group. -/
theorem isNonclassical_of_elementaryEmbedding {G : Type u} [Group G] {cl : ClosureOperator (Set G)}
    (h : IsHomogeneousPregeometry G cl) {C : Type w} [Group C] (f : G ↪ₑ[Language.group] C)
    (hC : ∃ a b : C, a * b ≠ b * a) {N : Type w} [Group N] [Infinite N]
    (j : N ↪ₑ[Language.group] C) {I : Set N} (hI : #I = #N)
    (hind : (genericClosure h f).IsIndependentOver ∅ (j '' I))
    (hN : ∀ (n : ℕ) (a b : Fin n → N), Language.group.SameType (j ∘ a) (j ∘ b) →
      ∃ σ : C ≃[Language.group] C, (∀ i, σ (j (a i)) = j (b i)) ∧
        ∀ x, σ x ∈ range j ↔ x ∈ range j) : IsNonclassical N := by
  classical
  let cl' : ClosureOperator (Set N) := comapClosure (genericClosure h f) j
  have hcl' : cl'.IsPregeometry := isPregeometry_comapClosure (isPregeometry_genericClosure h f)
  refine ⟨inferInstance, exists_mul_ne_mul_of_elementaryEmbedding j hC, cl', hcl', ?_, ?_⟩
  · -- a basis
    obtain ⟨B, hIB, hB⟩ := hcl'.exists_isBasisOver_superset (subset_univ I)
      (isIndependentOver_comapClosure j.injective hind)
    exact ⟨B, hB, le_antisymm (Cardinal.mk_set_le B) (hI ▸ Cardinal.mk_le_mk_of_subset hIB)⟩
  · intro A hA x y hx hy
    -- the finite tuples that consist of `A` and of `x` or `y`
    have : Finite A := hA
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
    let a (z : N) : Fin (n + 1) → N := Fin.lastCases z fun i => (e.symm i : N)
    have haj (z : N) : j ∘ a z = Sum.elim (fun _ : Unit => j z) (fun c : (j '' A : Set C) =>
        (c : C)) ∘ Fin.lastCases (.inl ()) fun i =>
          .inr ⟨j (e.symm i), mem_image_of_mem j (e.symm i).2⟩ := by
      funext i
      cases i using Fin.lastCases <;> simp [a]
    have hxy : Language.group.SameType (j ∘ a x) (j ∘ a y) := by
      rw [haj, haj]
      exact (sameTypeOver_of_notMem h f hx hy).comp _
    obtain ⟨σ, hσ, hσN⟩ := hN (n + 1) (a x) (a y) hxy
    obtain ⟨τ, hτ⟩ := exists_mulEquiv j σ hσN
    refine ⟨τ, fun B => ?_, fun b hb => j.injective ?_, j.injective ?_⟩
    · -- the closure operator is preserved
      ext z
      obtain ⟨z, rfl⟩ := τ.surjective z
      rw [τ.injective.mem_set_image, mem_comapClosure, mem_comapClosure, hτ]
      have himage : j '' (τ '' B) = σ '' (j '' B) := by
        rw [image_image, image_image]
        exact image_congr fun z _ => hτ z
      rw [himage, ← image_genericClosure, σ.injective.mem_set_image]
    · have := hσ (e ⟨b, hb⟩).castSucc
      simpa [a, hτ] using this
    · have := hσ (Fin.last n)
      simpa [a, hτ] using this

/-- **From one group to non-classical groups in all infinite cardinalities** (Remark 2.7 of the
paper). Let `G` be a group that is not abelian, with a pregeometry `cl` of infinite dimension such
that for every finite set `A` and all `x` and `y` outside of `cl A` some automorphism of `G` fixes
`A` pointwise and maps `x` to `y`. Let `κ` be an infinite cardinal. Then there is a non-classical
group `N` of cardinality `κ` that is elementarily equivalent to `G`. If `κ` is at least the
cardinality of `G`, then `N` is an elementary extension of `G`.

A countable group `G` as above is constructed in `Formalized.P0038.Group.Main`
(`P0038.exists_isHomogeneousPregeometry`). -/
theorem IsHomogeneousPregeometry.exists_isNonclassical {G : Type u} [Group G]
    {cl : ClosureOperator (Set G)} (h : IsHomogeneousPregeometry G cl)
    (hG : ∃ a b : G, a * b ≠ b * a) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (N : Type u) (_ : Group N), IsNonclassical N ∧ #N = κ ∧ (G ≅[Language.group] N) ∧
      (#G ≤ κ → Nonempty (G ↪ₑ[Language.group] N)) := by
  classical
  -- a large elementary extension
  obtain ⟨C, S, ⟨f⟩, hC⟩ := exists_isMonster.{0, 0, u, u} (L := Language.group) G κ
  obtain ⟨_, rfl⟩ := exists_structureOfGroup_eq S
    ((f.theory_model_iff _).1 (TauCeti.Group.model_group G))
  -- an independent sequence of length `κ`
  let W : Type u := κ.ord.ToType
  have hWcard : #W = κ := Cardinal.mk_ord_toType _
  have hW (a : W) : #(Iio a) < κ :=
    (Cardinal.mk_Iio_lt a (by rw [hWcard, Ordinal.type_toType])).trans_eq hWcard
  obtain ⟨c, hc⟩ := exists_forall_realizes hκ hC.isSaturated (genericType h f) hW
  obtain ⟨hcinj, hcind⟩ := isIndependentOver_range (isPregeometry_genericClosure h f)
    fun a => (notMem_genericClosure h f).2 (hc a)
  -- the elementary submodel
  let X : Set C := range c ∪ if #G ≤ κ then range f else ∅
  have hX : #X ≤ κ := by
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hκ ?_ ?_)
    · exact Cardinal.mk_range_le.trans hWcard.le
    · split_ifs with hGκ
      · exact Cardinal.mk_range_le.trans hGκ
      · simp
  have hL : Cardinal.lift.{u} Language.group.card ≤ Cardinal.lift.{0} κ := by
    refine le_trans ?_ (Cardinal.aleph0_le_lift.2 hκ)
    exact Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0_iff.2 inferInstance)
  obtain ⟨N₀, hXN, hNκ, hN⟩ := exists_elementarySubstructure_forall_exists_equiv (C := C)
    (fun n a b hab => by
      obtain ⟨σ, hσ⟩ := hC.exists_equiv (ι := ULift.{u} (Fin n)) (a ∘ ULift.down)
        (b ∘ ULift.down) ((Cardinal.mk_lt_aleph0 _).trans_le hκ) (hab.comp ULift.down)
      exact ⟨σ, fun i => hσ ⟨i⟩⟩) hκ hL hX
  obtain ⟨_, j, hj⟩ := exists_group_elementaryEmbedding N₀
  have hjN (x : C) : x ∈ range j ↔ x ∈ N₀ :=
    ⟨fun ⟨y, hy⟩ => hy ▸ (hj y).symm ▸ y.2, fun hx => ⟨⟨x, hx⟩, hj _⟩⟩
  let I : Set N₀ := {x | j x ∈ range c}
  have hjI : j '' I = range c := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨a, rfl⟩
    exact (hjN _).2 (hXN (.inl (mem_range_self a)))
  have hIκ : #I = κ := by
    rw [← Cardinal.mk_image_eq (f := j) j.injective, hjI, Cardinal.mk_range_eq c hcinj, hWcard]
  have hNcard : #N₀ = κ := le_antisymm hNκ (hIκ ▸ Cardinal.mk_set_le I)
  have : Infinite N₀ := Cardinal.infinite_iff.2 (hNcard ▸ hκ)
  refine ⟨N₀, inferInstance, ?_, hNcard, ?_, fun hGκ => ?_⟩
  · refine isNonclassical_of_elementaryEmbedding h f (exists_mul_ne_mul f hG) j
      (hIκ.trans hNcard.symm) (hjI ▸ hcind) fun n a b hab => ?_
    obtain ⟨σ, hσ, hσN⟩ := hN n (j ∘ a) (j ∘ b) (fun i => (hjN _).1 (mem_range_self _))
      (fun i => (hjN _).1 (mem_range_self _)) hab
    exact ⟨σ, hσ, fun x => (hjN _).trans ((hσN x).trans (hjN x).symm)⟩
  · exact f.elementarilyEquivalent.trans j.elementarilyEquivalent.symm
  · -- the embedding of `G`
    have hfN (g : G) : ∃ x : N₀, j x = f g :=
      (hjN _).2 (hXN (.inr (by rw [ite_eq_left hGκ]; exact mem_range_self g)))
    choose k hk using hfN
    refine ⟨⟨k, fun n φ x => ?_⟩⟩
    rw [← j.map_formula, ← f.map_formula]
    exact iff_of_eq (congrArg _ (funext fun i => hk (x i)))

/-- For every non-classical group `G` and every infinite cardinal `κ` there is a non-classical group
of cardinality `κ` that is elementarily equivalent to `G`, and that is an elementary extension of
`G` if `κ` is at least the cardinality of `G`. That there is a non-classical group `G` is
`P0038.exists_isNonclassical`. -/
theorem IsNonclassical.exists_isNonclassical {G : Type u} [Group G] (hG : IsNonclassical G)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (N : Type u) (_ : Group N), IsNonclassical N ∧ #N = κ ∧ (G ≅[Language.group] N) ∧
      (#G ≤ κ → Nonempty (G ↪ₑ[Language.group] N)) :=
  let ⟨_, h, _⟩ := hG.exists_isHomogeneousPregeometry
  h.exists_isNonclassical hG.2.1 hκ

/-! ### Non-classical groups that are regular -/

/-- If `x` is not in the closure of `A` in `G`, then in the elementary extension `C` it realizes the
restriction of the generic type to the image of `A`. -/
theorem realizes_image_of_notMem {G : Type u} [Group G] {cl : ClosureOperator (Set G)}
    (h : IsHomogeneousPregeometry G cl) {C : Type w} [Group C] (f : G ↪ₑ[Language.group] C)
    {A : Set G} {x : G} (hx : x ∉ cl A) : (genericType h f).Realizes (f '' A) fun _ => f x := by
  refine realizes_iff_fin.2 fun n ψ b hb hψ => ?_
  choose a ha hab using hb
  obtain rfl : b = f ∘ a := (funext hab).symm
  rw [contains_genericType_iff_realize, f.map_formula] at hψ
  obtain ⟨s, hs⟩ := h.exists_finset ψ
  have hxa : x ∈ solutions ψ a :=
    (hs a (range a) (finite_range a) fun i _ => cl.le_closure _ (mem_range_self i)).1.1 hψ
      fun hx' => hx (cl.monotone (range_subset_iff.2 ha) hx')
  have : Sum.elim (fun _ : Unit => f x) (f ∘ a) = f ∘ Sum.elim (fun _ => x) a := by
    ext (i | i) <;> rfl
  rw [this]
  exact (f.map_formula ψ _).2 hxa

/-- **Saturated non-classical groups** (Remark 2.7 of the paper). Let `G` be a group that is not
abelian, with a pregeometry of infinite dimension that has property (H). Let `lam` be an infinite
cardinal, and let `κ` be a cardinal with `2 ≤ κ` and `κ ^ lam ≤ κ`, for example `κ = 2 ^ lam`. Then
the non-classical group `N` of cardinality `κ` in
`P0038.IsHomogeneousPregeometry.exists_isNonclassical` can be chosen in such a way that it is
`lam⁺`-saturated and strongly `lam⁺`-homogeneous, where `lam⁺` is the successor cardinal of `lam`.

The paper says this for every regular uncountable cardinal `ν` with `κ ^ (<ν) = κ`. This theorem is
the case `ν = lam⁺`. -/
theorem IsHomogeneousPregeometry.exists_isNonclassical_isMonster {G : Type u} [Group G]
    {cl : ClosureOperator (Set G)} (h : IsHomogeneousPregeometry G cl)
    (hG : ∃ a b : G, a * b ≠ b * a) {lam κ : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) (hκ₂ : 2 ≤ κ)
    (hκ : κ ^ lam ≤ κ) :
    ∃ (N : Type u) (_ : Group N), IsNonclassical N ∧ #N = κ ∧ (G ≅[Language.group] N) ∧
      (#G ≤ κ → Nonempty (G ↪ₑ[Language.group] N)) ∧
      Language.group.IsMonster (Order.succ lam) N := by
  have hκ₀ : ℵ₀ ≤ κ := hlam.trans
    ((Cardinal.cantor lam).le.trans ((Cardinal.power_le_power_right hκ₂).trans hκ))
  -- a non-classical group `N₀` of cardinality `κ`, with a basis `B` of cardinality `κ`
  obtain ⟨N₀, _, hN₀, hcard, hGN, hemb⟩ := h.exists_isNonclassical hG hκ₀
  obtain ⟨hinf, hcomm, cl₀, hcl₀, ⟨B, hB, hBcard⟩, hhom⟩ := hN₀
  have h₀ : IsHomogeneousPregeometry N₀ cl₀ := by
    refine ⟨hcl₀, ⟨B, ?_, hB.isIndependentOver⟩, fun A hA x y hx hy => ?_⟩
    · rw [← infinite_coe_iff, Cardinal.infinite_iff, hBcard, ← Cardinal.infinite_iff]
      exact hinf
    · obtain ⟨σ, -, hσ⟩ := hhom A hA x y hx hy
      exact ⟨σ, hσ⟩
  -- a saturated elementary extension of `N₀` of the same cardinality
  have hL : Cardinal.lift.{u} Language.group.card ≤ lam :=
    (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0_iff.2 inferInstance)).trans hlam
  obtain ⟨N, S, ⟨g⟩, hN, hNκ⟩ := exists_isMonster_mk_le.{0, 0, u} (L := Language.group) N₀ hlam hL
    hκ hκ₂ (by simpa using hcard.le)
  obtain ⟨_, rfl⟩ := exists_structureOfGroup_eq S
    ((g.theory_model_iff _).1 (TauCeti.Group.model_group N₀))
  have hNcard : #N = κ :=
    le_antisymm hNκ (hcard ▸ Cardinal.mk_le_of_injective g.injective)
  have : Infinite N := Cardinal.infinite_iff.2 (hNcard ▸ hκ₀)
  refine ⟨N, inferInstance, ?_, hNcard, hGN.trans g.elementarilyEquivalent,
    fun hGκ => (hemb hGκ).map g.comp, hN⟩
  -- the image of `B` is independent for the closure operator of the generic type
  let j : N ↪ₑ[Language.group] N := ElementaryEmbedding.refl _ N
  have hj : (j : N → N) = id := rfl
  refine isNonclassical_of_elementaryEmbedding h₀ g (exists_mul_ne_mul g hcomm) j (I := g '' B)
    ?_ ?_ fun n a b hab => ?_
  · rw [Cardinal.mk_image_eq g.injective, hBcard, hcard, hNcard]
  · rw [hj, image_id]
    rintro _ ⟨x, hx, rfl⟩
    rw [empty_union, ← image_singleton, ← image_sdiff g.injective, notMem_genericClosure]
    refine realizes_image_of_notMem h₀ g ?_
    simpa using hB.isIndependentOver.notMem_closure hx
  · obtain ⟨σ, hσ⟩ := hN.exists_equiv (ι := ULift.{u} (Fin n)) (a ∘ ULift.down) (b ∘ ULift.down)
      ((Cardinal.mk_lt_aleph0 _).trans_le (hlam.trans (Order.le_succ lam)))
      ((show Language.group.SameType a b from hab).comp ULift.down)
    exact ⟨σ, fun i => hσ ⟨i⟩, fun x => by simp [hj]⟩

/-- **Some regular groups are non-classical, if there is a non-classical group.** Let `G` be a group
that is not abelian, with a pregeometry of infinite dimension that has property (H). Then for every
cardinal `μ` there is an elementary extension of `G` that is a non-classical group and a regular
group with respect to some cardinal `ν ≥ μ`. -/
theorem IsHomogeneousPregeometry.exists_isNonclassical_isRegularGroup {G : Type u} [Group G]
    {cl : ClosureOperator (Set G)} (h : IsHomogeneousPregeometry G cl)
    (hG : ∃ a b : G, a * b ≠ b * a) (μ : Cardinal.{u}) :
    ∃ (N : Type u) (_ : Group N) (ν : Cardinal.{u}), Nonempty (G ↪ₑ[Language.group] N) ∧
      IsNonclassical N ∧ μ ≤ ν ∧ IsRegularGroup ν N := by
  let lam : Cardinal.{u} := max ℵ₀ (max μ #G)
  have hlam : ℵ₀ ≤ lam := le_max_left _ _
  have hκ : ((2 : Cardinal.{u}) ^ lam) ^ lam ≤ 2 ^ lam := by
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hlam]
  have hκ₂ : (2 : Cardinal.{u}) ≤ 2 ^ lam :=
    (Cardinal.ofNat_le_aleph0.trans hlam).trans (Cardinal.cantor lam).le
  obtain ⟨N, _, hN, -, -, hemb, hmon⟩ := h.exists_isNonclassical_isMonster hG hlam hκ₂ hκ
  obtain ⟨f⟩ := hemb (((le_max_right μ #G).trans (le_max_right _ _)).trans (Cardinal.cantor lam).le)
  exact ⟨N, inferInstance, Order.succ lam, ⟨f⟩, hN,
    ((le_max_left μ #G).trans (le_max_right _ _)).trans (Order.le_succ lam),
    isRegularGroup h f (hlam.trans_lt (Order.lt_succ lam)) hmon⟩

/-! ### Quasi-minimal groups -/

/-- **One group gives a quasi-minimal group that is not abelian.** Let `G` be a group of any
cardinality that is not abelian, with a pregeometry of infinite dimension that has property (H).
Then there is a quasi-minimal group of cardinality `ℵ₁` that is elementarily equivalent to `G`. It
is not abelian. It is not needed that the automorphisms in property (H) preserve the closure
operator. -/
theorem IsHomogeneousPregeometry.exists_elementarilyEquivalent_isQuasiMinimal {G : Type u}
    [Group G] {cl : ClosureOperator (Set G)} (h : IsHomogeneousPregeometry G cl)
    (hG : ∃ a b : G, a * b ≠ b * a) :
    ∃ (M : Type u) (_ : Group M), (G ≅[Language.group] M) ∧ #M = ℵ₁ ∧ IsQuasiMinimal M ∧
      ∃ a b : M, a * b ≠ b * a := by
  obtain ⟨N, _, hN, hNcard, hGN, -⟩ := h.exists_isNonclassical hG le_rfl
  have : Countable N := Cardinal.mk_le_aleph0_iff.1 hNcard.le
  obtain ⟨M, _, ⟨f⟩, hM⟩ := hN.exists_isQuasiMinimal
  exact ⟨M, inferInstance, hGN.trans f.elementarilyEquivalent, hM⟩

end P0038
