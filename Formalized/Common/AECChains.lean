module

public import Formalized.Common.AECSuperstable
public import Mathlib.ModelTheory.DirectLimit

/-!
# Abstract elementary classes: the existence of chains

Let `K` be an abstract elementary class, and let `κ` be an infinite cardinal such that every model
of cardinality `κ` has a universal extension of cardinality `κ`
(`AEC.HasUniversalExtensions κ`). Then for every model `M` of cardinality `κ` and every ordinal
`δ < κ⁺` there is a continuous universal chain of models of cardinality `κ` that begins with `M` and
has the length `δ + 1` (`AEC.HasUniversalExtensions.exists_isLimitModelOver`). In particular, there
are limit models over `M` of all lengths.

## The proof

A chain is built by recursion. In order to have inclusions, and not only embeddings, we work with
models whose elements are elements of a fixed set `Ω` with more than `κ` elements (`AEC.OnSet`).

* Every strong extension of such a model `A` is isomorphic over `A` to a model of this kind, because
  the complement of `A` in `Ω` is large (`AEC.OnSet.exists_extension`).
* The union of a chain of at most `κ` such models is a model of this kind
  (`AEC.OnSet.exists_union`). Its structure is that of the direct limit.
* `Ordinal.exists_rec` is a general principle of recursion with choices.
-/

@[expose] public section

universe u v

open Cardinal

/-- **Recursion with choices.** Suppose that, for every ordinal `α` and all values `f β` for `β < α`
that are good, there is a good value at `α`. Then there is a function all of whose values are good.
Whether a value is good may depend on the values before it. -/
theorem Ordinal.exists_rec {C : Ordinal.{u} → Type v} [∀ α, Nonempty (C α)]
    (Good : ∀ α, (∀ β < α, C β) → C α → Prop)
    (h : ∀ α (f : ∀ β < α, C β),
      (∀ β (hβ : β < α), Good β (fun γ hγ => f γ (hγ.trans hβ)) (f β hβ)) → ∃ x, Good α f x) :
    ∃ f : ∀ α, C α, ∀ α, Good α (fun β _ => f β) (f α) := by
  classical
  let F : ∀ α, (∀ β < α, C β) → C α := fun α f =>
    if h : ∃ x, Good α f x then h.choose else Classical.arbitrary _
  refine ⟨lt_wf.fix F, fun α => ?_⟩
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have h1 := h α (fun β _ => lt_wf.fix F β) ih
    have h2 : lt_wf.fix F α = h1.choose := by
      rw [WellFoundedLT.fix_eq]
      exact dite_eq_left h1
    rw [h2]
    exact h1.choose_spec

namespace FirstOrder.Language.AEC

variable {L : Language.{u, u}} (K : L.AEC) (κ : Cardinal.{u})

/-- Every model `M` of cardinality `κ` has a strong extension of cardinality `κ` that is universal
over `M`. -/
def HasUniversalExtensions : Prop :=
  ∀ M : K.Model κ, ∃ (N : K.Model κ) (f : M ↪[L] N), K.IsStrong f ∧
    ∀ (P : K.Model κ) (g : M ↪[L] P), K.IsStrong g →
      ∃ h : P ↪[L] N, K.IsStrong h ∧ ∀ m, h (g m) = f m

/-! ### Models on subsets of a fixed set -/

/-- A model of cardinality `κ` whose elements are elements of the set `Ω`. -/
structure OnSet (Ω : Type u) where
  /-- The set of the elements. -/
  set : Set Ω
  [str : L.Structure set]
  mem : K.Mem set
  card_eq : #set = κ

namespace OnSet

variable {K κ} {Ω : Type u}

attribute [instance] OnSet.str

/-- A model on a subset of `Ω`, as a model. -/
abbrev toModel (A : K.OnSet κ Ω) : K.Model κ := ⟨A.set, A.mem, A.card_eq⟩

/-- `A ≤ B` if the inclusion of `A` in `B` is a strong embedding. -/
instance : Preorder (K.OnSet κ Ω) where
  le A B := ∃ f : A.set ↪[L] B.set, K.IsStrong f ∧ ∀ x, (f x : Ω) = x
  le_refl A := ⟨.refl L _, isStrong_equiv (Equiv.refl L A.set) A.mem, fun _ => rfl⟩
  le_trans A B C := fun ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩ =>
    ⟨g.comp f, hg.comp hf, fun x => (hg' _).trans (hf' x)⟩

/-- The inclusion of `A` in `B`. -/
noncomputable def incl {A B : K.OnSet κ Ω} (h : A ≤ B) : A.set ↪[L] B.set := h.choose

theorem isStrong_incl {A B : K.OnSet κ Ω} (h : A ≤ B) : K.IsStrong (incl h) := h.choose_spec.1

@[simp] theorem coe_incl {A B : K.OnSet κ Ω} (h : A ≤ B) (x : A.set) : (incl h x : Ω) = x :=
  h.choose_spec.2 x

theorem set_subset {A B : K.OnSet κ Ω} (h : A ≤ B) : A.set ⊆ B.set := fun x hx => by
  have h1 := (incl h ⟨x, hx⟩).2
  rwa [coe_incl] at h1

theorem mem_range_incl {A B : K.OnSet κ Ω} (h : A ≤ B) {x : B.set} :
    x ∈ (incl h).toHom.range ↔ (x : Ω) ∈ A.set :=
  ⟨fun ⟨y, hy⟩ => hy ▸ (coe_incl h y).symm ▸ y.2, fun hx => ⟨⟨x, hx⟩, Subtype.ext (coe_incl h _)⟩⟩

/-- Let `N` be a strong extension of `A`. If `Ω` has more than `κ` elements, then `N` is isomorphic
over `A` to a model on a subset of `Ω`. -/
theorem exists_extension (hκ : ℵ₀ ≤ κ) (hΩ : κ < #Ω) (A : K.OnSet κ Ω) (N : K.Model κ)
    (f : A.set ↪[L] N) (hf : K.IsStrong f) :
    ∃ (B : K.OnSet κ Ω) (g : N ≃[L] B.set), A ≤ B ∧ ∀ x, (g (f x) : Ω) = x := by
  classical
  -- there is enough room outside of `A` for the new elements
  obtain ⟨j⟩ : Nonempty (↥(Set.range f)ᶜ ↪ ↥A.setᶜ) := by
    rw [← Cardinal.le_def]
    have h1 : #A.set + #(A.setᶜ : Set Ω) = #Ω := mk_sum_compl _
    have h2 : κ ≤ #(A.setᶜ : Set Ω) := by
      by_contra! h3
      exact (add_lt_of_lt (hκ.trans hΩ.le) (A.card_eq.trans_lt hΩ) (h3.trans hΩ)).ne h1
    exact (mk_set_le _).trans (N.card_eq.trans_le h2)
  let i : N → Ω := fun n => if h : ∃ x, f x = n then (h.choose : Ω) else j ⟨n, h⟩
  have hi1 (x : A.set) : i (f x) = x := by
    have h : ∃ y, f y = f x := ⟨x, rfl⟩
    simp only [i, dite_eq_left h]
    exact congrArg Subtype.val (f.injective h.choose_spec)
  have hi2 (n) (h : ¬ ∃ x, f x = n) : i n = j ⟨n, h⟩ := dite_eq_right h
  have hi : Function.Injective i := by
    intro n n' h
    by_cases h1 : ∃ x, f x = n <;> by_cases h2 : ∃ x, f x = n'
    · obtain ⟨x, rfl⟩ := h1
      obtain ⟨x', rfl⟩ := h2
      rw [hi1, hi1] at h
      rw [Subtype.ext h]
    · obtain ⟨x, rfl⟩ := h1
      rw [hi1, hi2 _ h2] at h
      exact ((j ⟨n', h2⟩).2 (h ▸ x.2)).elim
    · obtain ⟨x, rfl⟩ := h2
      rw [hi1, hi2 _ h1] at h
      exact ((j ⟨n, h1⟩).2 (h.symm ▸ x.2)).elim
    · rw [hi2 _ h1, hi2 _ h2] at h
      exact congrArg Subtype.val (j.injective (Subtype.ext h))
  let e : N ≃ Set.range i := .ofInjective i hi
  let _ : L.Structure (Set.range i) := e.inducedStructure
  let g : N ≃[L] Set.range i := e.inducedStructureEquiv
  exact ⟨⟨Set.range i, K.mem_of_equiv g N.mem, (mk_range_eq i hi).trans N.card_eq⟩, g,
    ⟨g.toEmbedding.comp f, (isStrong_equiv g N.mem).comp hf, hi1⟩, hi1⟩

/-- The union of a nonempty chain of at most `κ` models on subsets of `Ω` is a model on a subset of
`Ω`. -/
theorem exists_union (hκ : ℵ₀ ≤ κ) {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (hι : #ι ≤ κ) (c : ι → K.OnSet κ Ω) (hc : Monotone c) :
    ∃ U : K.OnSet κ Ω, (∀ i, c i ≤ U) ∧ U.set = ⋃ i, (c i).set := by
  let f (i j : ι) (h : i ≤ j) : (c i).set ↪[L] (c j).set := incl (hc h)
  have : DirectedSystem (fun i => (c i).set) fun i j h => f i j h :=
    ⟨fun i x => Subtype.ext (coe_incl _ _), fun i j k hij hjk x => Subtype.ext (by simp [f])⟩
  let D := DirectLimit (fun i => (c i).set) f
  let of (i : ι) : (c i).set ↪[L] D := DirectLimit.of L ι (fun i => (c i).set) f i
  have hof (i j) (h : i ≤ j) (x) : of j (f i j h x) = of i x :=
    DirectLimit.of_f (hij := h)
  have hval (i j) (x : (c i).set) (y : (c j).set) : of i x = of j y ↔ (x : Ω) = y := by
    rw [← hof i _ (le_max_left i j), ← hof j _ (le_max_right i j), (of _).injective.eq_iff,
      Subtype.ext_iff, coe_incl, coe_incl]
  -- the elements of the direct limit, as elements of `Ω`
  choose a b hab using fun d : D => DirectLimit.exists_of d
  let v : D → Ω := fun d => (b d : Ω)
  have hv (i) (x : (c i).set) : v (of i x) = x := (hval _ _ _ _).1 (hab _)
  have hvi : Function.Injective v := by
    intro d d' h
    rw [← hab d, ← hab d']
    exact (hval _ _ _ _).2 h
  let e : D ≃ Set.range v := .ofInjective v hvi
  let _ : L.Structure (Set.range v) := e.inducedStructure
  let g : D ≃[L] Set.range v := e.inducedStructureEquiv
  have hr : Set.range v = ⋃ i, (c i).set := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion]
    exact ⟨fun ⟨d, hd⟩ => ⟨a d, hd ▸ (b d).2⟩, fun ⟨i, hi⟩ => ⟨of i ⟨x, hi⟩, hv i _⟩⟩
  -- the embeddings into the direct limit are strong
  have hs (i) : K.IsStrong (of i) := by
    refine K.strong_of_chain (fun i => (of i).toHom.range) (fun i j h => ?_) (fun i j h => ?_)
      DirectLimit.iSup_range_of_eq_top i
    · rintro _ ⟨x, rfl⟩
      exact ⟨f i j h x, hof i j h x⟩
    · have h1 := K.strong_map_equiv (of j).equivRange (isStrong_incl (hc h))
      convert h1 using 1
      ext y
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨f i j h x, ⟨x, rfl⟩, Subtype.ext ((hof i j h x).trans hx)⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, (hof i j h x).symm⟩
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  have hD : K.Mem D := (hs i₀).mem_right
  have hcard : #(Set.range v) = κ := by
    rw [hr]
    refine le_antisymm ((mk_iUnion_le _).trans ?_) ?_
    · exact (mul_le_mul' hι (ciSup_le' fun i => (c i).card_eq.le)).trans (mul_eq_self hκ).le
    · exact (c i₀).card_eq.symm.trans_le
        (mk_le_mk_of_subset (Set.subset_iUnion (fun i => (c i).set) i₀))
  exact ⟨⟨Set.range v, K.mem_of_equiv g hD, hcard⟩, fun i =>
    ⟨g.toEmbedding.comp (of i), (isStrong_equiv g hD).comp (hs i), hv i⟩, hr⟩

/-- **Chains.** Suppose that every model `A` on a subset of `Ω` has an extension `B` with the
property `R A B`. Then for every `A` and every ordinal `δ < κ⁺` there is an increasing chain
`(c α)_{α ≤ δ}` with `c 0 = A` that has this property at every step and is continuous. The chain is
constant from `δ` on. -/
theorem exists_chain (hκ : ℵ₀ ≤ κ) {R : K.OnSet κ Ω → K.OnSet κ Ω → Prop}
    (hR : ∀ A, ∃ B, A ≤ B ∧ R A B) (A : K.OnSet κ Ω) {δ : Ordinal.{u}} (hδ : δ.card ≤ κ) :
    ∃ c : Ordinal.{u} → K.OnSet κ Ω, c 0 = A ∧ Monotone c ∧ (∀ α, δ ≤ α → c α = c δ) ∧
      (∀ α < δ, R (c α) (c (α + 1))) ∧
      ∀ β ≤ δ, Order.IsSuccLimit β → (c β).set = ⋃ α : Set.Iio β, (c α).set := by
  have : Nonempty (K.OnSet κ Ω) := ⟨A⟩
  obtain ⟨c, hc⟩ := Ordinal.exists_rec (C := fun _ => K.OnSet κ Ω)
    (fun α f x => α ≤ δ → (α = 0 → x = A) ∧ (∀ β (hβ : β < α), f β hβ ≤ x) ∧
      (∀ β (hβ : β < α), α = β + 1 → R (f β hβ) x) ∧
      (Order.IsSuccLimit α → x.set = ⋃ β : Set.Iio α, (f β β.2).set)) (by
    intro α f hf
    by_cases hα : α ≤ δ
    swap
    · exact ⟨A, fun h => absurd h hα⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hl
    · exact ⟨A, fun _ => ⟨fun _ => rfl, fun β hβ => absurd hβ (by simp),
        fun β hβ => absurd hβ (by simp), fun h => absurd rfl h.ne_bot⟩⟩
    · -- a successor step
      have hβ := Order.lt_succ β
      obtain ⟨B, hB, hRB⟩ := hR (f β hβ)
      refine ⟨B, fun _ => ⟨fun h => absurd h (Order.succ_ne_bot β), fun γ hγ => ?_,
        fun γ hγ h => ?_, fun h => absurd h (Order.not_isSuccLimit_succ β)⟩⟩
      · rcases (Order.lt_succ_iff.1 hγ).eq_or_lt with rfl | h
        · exact hB
        · exact ((hf β hβ (hβ.le.trans hα)).2.1 γ h).trans hB
      · obtain rfl : β = γ := by simpa using h
        exact hRB
    · -- a limit step
      let d : α.ToType → K.OnSet κ Ω := fun i => f i.toOrd i.toOrd.2
      have hd : Monotone d := by
        intro i j hij
        rcases hij.eq_or_lt with rfl | h
        · exact le_rfl
        · exact (hf j.toOrd j.toOrd.2 (j.toOrd.2.le.trans hα)).2.1 i.toOrd
            (Ordinal.ToType.mk.symm.lt_iff_lt.2 h)
      have : Nonempty α.ToType := Ordinal.nonempty_toType_iff.2 hl.ne_bot
      obtain ⟨U, hU, hU'⟩ := exists_union hκ
        (by simpa using (Ordinal.card_le_card hα).trans hδ) d hd
      refine ⟨U, fun _ => ⟨fun h => absurd h hl.ne_bot, fun β hβ => ?_,
        fun β hβ h => ?_, fun _ => hU'.trans ?_⟩⟩
      · simpa [d] using hU (Ordinal.ToType.mk ⟨β, hβ⟩)
      · exact absurd hl (h ▸ Order.not_isSuccLimit_add_one β)
      · exact Ordinal.ToType.mk.symm.toEquiv.iSup_comp
          (g := fun β : Set.Iio α => (f β β.2).set))
  refine ⟨fun α => c (min α δ), ?_, fun α β h => ?_, fun α h => by simp [h], fun α hα => ?_,
    fun β hβ hl => ?_⟩
  · simpa using (hc 0 (zero_le)).1 rfl
  · rcases (min_le_min_right δ h).eq_or_lt with h1 | h1
    · exact (congrArg c h1).le
    · exact (hc _ (min_le_right _ _)).2.1 _ h1
  · have h1 : α + 1 ≤ δ := Order.add_one_le_of_lt hα
    simpa [hα.le, h1] using (hc _ h1).2.2.1 α (by simp) rfl
  · change (c (min β δ)).set = ⋃ α : Set.Iio β, (c (min α δ)).set
    rw [min_eq_left hβ, (hc β hβ).2.2.2 hl]
    refine iSup_congr fun α => ?_
    rw [min_eq_left (α.2.le.trans hβ)]

end OnSet

variable {K κ}

open OnSet in
/-- **Existence of limit models.** Suppose that every model of cardinality `κ` has a universal
extension. For every model `M` of cardinality `κ` and every ordinal `δ < κ⁺` there is a continuous
universal chain `(S α)_{α ≤ δ}` of models of cardinality `κ` that begins with `M`. -/
theorem HasUniversalExtensions.exists_isLimitModelOver (h : K.HasUniversalExtensions κ)
    (hκ : ℵ₀ ≤ κ) (M : K.Model κ) {δ : Ordinal.{u}} (hδ : δ.card ≤ κ) :
    ∃ (N : K.Model κ) (f : M ↪[L] N), K.IsLimitModelOver κ δ f := by
  let Ω : Type u := (Order.succ κ).out
  have hΩ : κ < #Ω := (Order.lt_succ κ).trans_eq (mk_out _).symm
  -- a copy of `M` on a subset of `Ω`
  obtain ⟨A, ⟨g₀⟩⟩ : ∃ A : K.OnSet κ Ω, Nonempty (M ≃[L] A.set) := by
    obtain ⟨j⟩ : Nonempty (M ↪ Ω) := M.card_eq.trans_le hΩ.le
    let e : M ≃ Set.range j := .ofInjective j j.injective
    let _ : L.Structure (Set.range j) := e.inducedStructure
    let g : M ≃[L] Set.range j := e.inducedStructureEquiv
    exact ⟨⟨Set.range j, K.mem_of_equiv g M.mem, (mk_range_eq j j.injective).trans M.card_eq⟩, ⟨g⟩⟩
  obtain ⟨c, hc0, hmono, hconst, hstep, hlim⟩ := exists_chain hκ
    (R := fun A B => ∀ (P : K.Model κ) (g : A.set ↪[L] P), K.IsStrong g →
      ∃ h : P ↪[L] B.set, K.IsStrong h ∧ ∀ a, (h (g a) : Ω) = a) (by
    intro A
    obtain ⟨N, f, hf, hN⟩ := h A.toModel
    obtain ⟨B, g, hAB, hg⟩ := exists_extension hκ hΩ A N f hf
    refine ⟨B, hAB, fun P g' hg' => ?_⟩
    obtain ⟨k, hk, hk'⟩ := hN P g' hg'
    exact ⟨g.toEmbedding.comp k, (isStrong_equiv g N.mem).comp hk,
      fun a => (congrArg (fun n => (g n : Ω)) (hk' a)).trans (hg a)⟩) A hδ
  subst hc0
  have hle (α) : c α ≤ c δ := by
    rcases le_total α δ with h | h
    · exact hmono h
    · rw [hconst α h]
  let S (α : Ordinal.{u}) : L.Substructure (c δ).set := (incl (hle α)).toHom.range
  have hS {α} {x : (c δ).set} : x ∈ S α ↔ (x : Ω) ∈ (c α).set := mem_range_incl (hle α)
  have hSm {α β} (h : α ≤ β) : S α ≤ S β := fun x hx => hS.2 (set_subset (hmono h) (hS.1 hx))
  have hSc (α) : #(S α) = κ :=
    (mk_congr (incl (hle α)).equivRange.toEquiv).symm.trans (c α).card_eq
  refine ⟨(c δ).toModel, (incl (hle 0)).comp g₀.toEmbedding, S,
    ⟨fun α _ => isStrong_incl (hle α), fun α _ => hSc α, fun α β h _ => hSm h, fun α hα => ?_⟩,
    fun β hβ hl => ?_, ?_, ?_⟩
  · refine ⟨hSm (by simp), K.coherence (hSm (by simp)) (isStrong_incl _) (isStrong_incl _), hSc α,
      hSc _, fun P f hf => ?_⟩
    let e := (incl (hle α)).equivRange
    let e' := (incl (hle (α + 1))).equivRange
    obtain ⟨k, hk, hk'⟩ := hstep α (by simpa using hα) P (f.comp e.toEmbedding)
      (hf.comp (isStrong_equiv e (c α).mem))
    refine ⟨e'.toEmbedding.comp k, (isStrong_equiv e' (c (α + 1)).mem).comp hk, fun s => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective s
    exact Subtype.ext ((coe_incl _ _).trans ((hk' a).trans (coe_incl _ a).symm))
  · ext x
    rw [mem_iSup_Iio hl.ne_bot fun _ _ h _ => hSm h, hS, hlim β (Order.lt_add_one_iff.1 hβ) hl]
    simp [hS]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨m, rfl⟩ := g₀.surjective y
      exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨g₀ m, rfl⟩
  · exact top_le_iff.1 fun x _ => hS.2 x.2

end FirstOrder.Language.AEC
