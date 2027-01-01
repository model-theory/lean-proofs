module

public import Formalized.P0021.Field.Dimension
import Formalized.P0021.OneVariable
import Formalized.P0021.ResidueField
import Formalized.P0021.Vanishing

/-!
# Isomorphisms that are definable without the valuation

Let `K` be an algebraically closed valued field, let `F` be a field that is interpretable in the
field `K` (without the valuation), and let `e` be an isomorphism from `F` onto `K` that is definable
in the valued field. We prove that `e` is definable in the field `K`
(`P0021.definableOver_ring_of_def`).

*Proof.* We write "almost all" for "all but finitely many". There is a relation `S` between `F` and
`K` that is definable in the field, contains the graph of `e`, and has finite fibres over almost all
elements of `F`. For the coordinates of the representatives of `x` are related to `e x` by
polynomial equations (`P0021.exists_finite_relation`). We take such a relation whose fibres are as
small as possible (`P0021.exists_minimal_relation`). Then for every `a` in `F` the set `S x + e a`
is contained in `S (x + a)` for almost all `x`, because otherwise the elements `y` of `S x` with
`y + e a ∈ S (x + a)` would form smaller fibres. Let `D a` be the set of all `z` such that `S x + z`
is contained in `S (x + a)` for almost all `x`. This is a definable family, and `D a` is the coset
`e a + D 0` of a finite group. Now we choose `b` in `K` such that `b * z` does not belong to `D 0`
for all `z ≠ 0` in `D 0`. Then `z = e a` if and only if `z ∈ D a` and `b * z ∈ D (b' * a)`, where
`e b' = b`.

If `k` is the residue field of an algebraically closed valued field, then `k` is strongly minimal as
a field (`P0021.isStronglyMinimal_k`). This provides the hypothesis of the theorem in the case in
which we need it.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u w

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

/-- The addition and the multiplication of the residue field are definable in the valued field. -/
theorem definableFieldSort_k : DefinableFieldSort valLang K (k K) where
  definable_add := def_k_add .fst .snd
  definable_mul := def_k_mul .fst .snd

/-- The sets that are definable in the field `K` are definable in the valued field. -/
theorem isInduced_ring [CompatibleRing K] : IsInduced K Language.ring K := by
  have : (LHom.sumInl : Language.ring →ᴸ valLang).IsExpansionOn K :=
    (O K).isExpansionOn_valStructure
  exact ⟨fun hS => isDefinableSetOver_iff_definable.2 ((isDefinableSetOver_iff_definable.1
    hS).map_expansion (LHom.sumInl : Language.ring →ᴸ valLang))⟩

variable [IsAlgClosed K]

/-- The residue field is strongly minimal as a field. -/
theorem isStronglyMinimal_k [CompatibleRing (k K)] : Language.ring.IsStronglyMinimal (k K) := by
  refine ⟨IsAlgClosed.instInfinite, fun n φ => ?_⟩
  have := definableFieldSort_k (K := K)
  have h := definableOver_realize_ring (L := valLang) (M := K) (K := k K) (Empty.elim)
    (φ.relabel (Sum.inr : Fin n ⊕ Fin 1 → Empty ⊕ (Fin n ⊕ Fin 1)))
  have h₁ : Def[K] fun p : (Fin n → k K) × k K => φ.Realize (Sum.elim p.1 fun _ => p.2) := by
    refine (congrArg Def[K] (funext fun p => propext ?_)).mp (h.comp
      (g := fun p : (Fin n → k K) × k K => (Sum.elim p.1 fun _ => p.2, default)) ?_)
    · refine (iff_of_eq (congrArg _ (Subsingleton.elim _ _))).trans ((Formula.realize_relabel
        (M := k K) (φ := φ) (g := Sum.inr)
          (v := Sum.elim Empty.elim (Sum.elim p.1 fun _ => p.2))).trans ?_)
      rw [Sum.elim_comp_inr]
    · exact .prodMk (.sumElim .fst (.pi fun _ => .snd)) (.pi fun i => i.elim0)
  obtain ⟨N, hN⟩ := exists_encard_le_k (S := fun u => {y | φ.Realize (Sum.elim u fun _ => y)})
    (.ofPred h₁)
  exact ⟨N, hN⟩

/-! ### Isomorphisms -/

variable [CompatibleRing K] {F : Type w} [Field F] [PlotSpace Language.ring K F]
  [DefinableFieldSort Language.ring K F] [PlotSpace valLang K F] [IsSort valLang K F]
  [CommonSort K Language.ring K F] {e : F ≃+* K}

omit [DefinableFieldSort Language.ring K F] in
/-- There is a relation between `F` and `K` that is definable in the field `K`, contains the graph
of `e` and has finite fibres over almost all elements of `F`. -/
theorem exists_finite_relation [IsSort Language.ring K F] (hR : Language.ring.IsStronglyMinimal K)
    (he : Def[K] e) : ∃ S : F → Set K, Language.ring.DefinableOver (univ : Set K) S ∧
      (∀ x, e x ∈ S x) ∧ ∀ᶠ x in cofinite, (S x).Finite := by
  have _ : IsInduced K Language.ring K := isInduced_ring
  have := hR.isMinimalSort
  have := definableFieldSort_ring (K := K)
  obtain ⟨m, π, hπ, hπ'⟩ := IsSort.exists_param Language.ring K F
  obtain ⟨A, N₀, hA, hA'⟩ := exists_finite_choice_sort (L := Language.ring) (M := K)
    (S := fun x : F => {u : Fin m → K | π u = x}) (.ofPred (.eq_sort (hπ'.comp .snd) .fst))
  have hAfin (x : F) : (A x).Finite := finite_of_encard_le_coe (hA' x).2.1
  have hemb : Def[K] fun (x : K) (_ : Fin 1) => x := .pi fun _ => .id
  choose D p hp h using fun l => exists_curve hemb he hA hAfin l 0
  refine ⟨fun x => {y | ∃ u, u ∈ A x ∧ ∀ l, pol (p l) ![y, u l] = 0}, .ofPred ?_, fun x => ?_, ?_⟩
  · refine .exists_sort (.and (.mem (hA.comp (by fun_prop)) .snd) (.forall_finite fun l => ?_))
    unfold pol
    fun_prop
  · obtain ⟨u, hu⟩ := (hA' x).2.2 (hπ x)
    exact ⟨u, hu, fun l => h l x u hu⟩
  · have h₁ : {u : Fin m → K | ∀ l, u l ∈ {y | {x | pol (p l) ![x, y] = 0}.Infinite}}.Finite :=
      Finite.pi' fun l => finite_lines (hp l)
    filter_upwards [(h₁.image π).eventually_cofinite_notMem] with x hx
    refine ((hAfin x).biUnion (t := fun u => {y | ∀ l, pol (p l) ![y, u l] = 0})
      fun u hu => ?_).subset fun y ⟨u, hu, hy⟩ => mem_biUnion hu hy
    obtain ⟨l, hl⟩ : ∃ l, {y | pol (p l) ![y, u l] = 0}.Finite := by
      by_contra! h₂
      exact hx ⟨u, h₂, (hA' x).1 hu⟩
    exact hl.subset fun y hy => hy l

/-- Among the relations as in `P0021.exists_finite_relation` there is one whose fibres have the
smallest number of elements. -/
theorem exists_minimal_relation [IsMinimalSort Language.ring K F]
    (hR : Language.ring.IsStronglyMinimal K) (he : Def[K] e) :
    ∃ (S : F → Set K) (d : ℕ), Language.ring.DefinableOver (univ : Set K) S ∧
      (∀ᶠ x in cofinite, e x ∈ S x) ∧ (∀ᶠ x in cofinite, (S x).encard ≤ d) ∧
      ∀ S' : F → Set K, Language.ring.DefinableOver (univ : Set K) S' →
        (∀ᶠ x in cofinite, e x ∈ S' x) → ∀ᶠ x in cofinite, d ≤ (S' x).encard := by
  classical
  have := hR.isMinimalSort
  have h : ∃ (d : ℕ) (S : F → Set K), Language.ring.DefinableOver (univ : Set K) S ∧
      (∀ᶠ x in cofinite, e x ∈ S x) ∧ ∀ᶠ x in cofinite, (S x).encard ≤ d := by
    obtain ⟨S, hS, h₁, h₂⟩ := exists_finite_relation hR he
    obtain ⟨N, hN⟩ := IsMinimalSort.exists_infinite_or_encard_le hS
    exact ⟨N, S, hS, .of_forall h₁, h₂.mono fun x hx => (hN x).resolve_left (not_infinite.2 hx)⟩
  obtain ⟨d, ⟨S, hS, h₁, h₂⟩, hmin⟩ : ∃ d : ℕ, (∃ S : F → Set K, Language.ring.DefinableOver
      (univ : Set K) S ∧ (∀ᶠ x in cofinite, e x ∈ S x) ∧ ∀ᶠ x in cofinite, (S x).encard ≤ d) ∧
      ∀ d' : ℕ, d' < d → ¬ ∃ S : F → Set K, Language.ring.DefinableOver (univ : Set K) S ∧
        (∀ᶠ x in cofinite, e x ∈ S x) ∧ ∀ᶠ x in cofinite, (S x).encard ≤ d' :=
    ⟨Nat.find h, Nat.find_spec h, fun d hd => Nat.find_min h hd⟩
  refine ⟨S, d, hS, h₁, h₂, fun S' hS' h₃ => ?_⟩
  rcases d with _ | d
  · exact .of_forall fun _ => by simp
  refine ((IsMinimalSort.eventually_or (DefinableOver.encard_le (n := d) hS')).resolve_left
    fun h₄ => hmin d d.lt_succ_self ⟨S', hS', h₃, h₄⟩).mono fun x hx => ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact Order.add_one_le_of_lt (not_le.1 hx)

/-- **Isomorphisms that are definable without the valuation.** -/
theorem definableOver_ring_of_def (hR : Language.ring.IsStronglyMinimal K) (he : Def[K] e) :
    Language.ring.DefinableOver (univ : Set K) e := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  have _ : Infinite F := .of_injective e.symm e.symm.injective
  have _ : IsInduced K Language.ring K := isInduced_ring
  have := hR.isMinimalSort
  have := definableFieldSort_ring (K := K)
  have _ : IsMinimalSort Language.ring K F :=
    isMinimalSort (emb := fun (x : K) (_ : Fin 1) => x) (.pi fun _ => .id)
      (fun x y h => congrFun h 0) he
  obtain ⟨S, d, hS, hS₁, hS₂, hmin⟩ := exists_minimal_relation hR he
  have htrans {P : F → Prop} (a : F) (h : ∀ᶠ x in cofinite, P x) : ∀ᶠ x in cofinite, P (x + a) :=
    (add_left_injective a).tendsto_cofinite.eventually h
  -- the pairs `(a, z)` such that `S x + z` is contained in `S (x + a)` for almost all `x`
  let D (a : F) (z : K) : Prop := ∀ᶠ x in cofinite, ∀ y, y ∈ S x → y + z ∈ S (x + a)
  have hDd : Language.ring.DefinableOver (univ : Set K) fun q : F × K => D q.1 q.2 := by
    refine .eventually_sort (.forall_sort (.imp (.mem (hS.comp ?_) ?_) (.mem (hS.comp ?_) ?_)))
    all_goals fun_prop
  have hD (a : F) : D a (e a) := by
    have h₁ : ∀ᶠ x in cofinite, d ≤ {y | y ∈ S x ∧ y + e a ∈ S (x + a)}.encard := by
      refine hmin _ (.ofPred (.and (.mem (hS.comp .fst) .snd) (.mem (hS.comp ?_) ?_))) ?_
      · exact (DefinableOver.fst).field_add (.const_sort a)
      · exact (DefinableOver.snd).field_add (.const_sort (e a))
      · filter_upwards [hS₁, htrans a hS₁] with x hx hx'
        exact ⟨hx, by simpa using hx'⟩
    filter_upwards [h₁, hS₂] with x hx hx' y hy
    have h₂ := (finite_of_encard_le_coe hx').eq_of_subset_of_encard_le'
      (sep_subset (S x) fun y => y + e a ∈ S (x + a)) (hx'.trans hx)
    exact (h₂.ge hy).2
  -- the finite group of the elements `z` with `(0, z) ∈ D`
  have hD₀ {a : F} {z : K} (h : D a z) : D 0 (z - e a) := by
    filter_upwards [h, htrans a (hD (-a))] with x hx hx' y hy
    have h₁ := hx' _ (hx y hy)
    rw [add_neg_cancel_right, map_neg] at h₁
    rwa [add_zero, sub_eq_add_neg, ← add_assoc]
  have hfin : {z | D 0 z}.Finite := by
    by_contra hinf
    obtain ⟨J, hJ, hcard⟩ := (show {z | D 0 z}.Infinite from hinf).exists_subset_card_eq (d + 1)
    obtain ⟨x, hx, hx', hx''⟩ := (hS₁.and (hS₂.and
      ((eventually_all_finset J).2 fun z hz => hJ hz))).exists
    have h₁ : ((fun z => e x + z) '' J).encard ≤ d := by
      refine (encard_le_encard ?_).trans hx'
      rintro _ ⟨z, hz, rfl⟩
      simpa using hx'' z hz _ hx
    rw [(add_right_injective (e x)).encard_image, encard_coe_eq_coe_finsetCard, hcard] at h₁
    exact absurd h₁ (by exact_mod_cast Nat.not_succ_le_self d)
  -- an element that separates this group from its multiple
  obtain ⟨b, hb⟩ := (hfin.image2 (fun z z' => z / z') hfin).infinite_compl.nonempty
  refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp (hDd.and (hDd.comp
    (g := fun p : F × K => (e.symm b * p.1, b * p.2)) ?_)))
  · constructor
    · rintro ⟨h₁, h₂⟩
      by_contra hne
      refine hb ⟨_, hD₀ h₂, _, hD₀ h₁, ?_⟩
      have h₃ : p.2 - e p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      simp only [map_mul, RingEquiv.apply_symm_apply]
      rw [← mul_sub, mul_div_cancel_right₀ _ h₃]
    · rintro h
      rw [← h]
      exact ⟨hD _, by simpa using hD (e.symm b * p.1)⟩
  · exact .prodMk (.field_mul (.const_sort _) .fst) (.field_mul (.const_sort _) .snd)

end P0021
