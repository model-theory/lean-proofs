module

public import Formalized.Common.NSOP1.IndependenceLimits
import Mathlib.Data.Finset.Max

/-!
# Types that are finitely satisfiable in a model

The type of a tuple over a set `M ∪ B` is finitely satisfiable in `M`, or a coheir of its
restriction to `M`, if each of its formulas is true for some tuple from `M`.

* `FirstOrder.Language.CoheirIndep M A B`: the type of `A` over `M ∪ B` is finitely satisfiable in
  `M`. This is one of the independence relations of `Formalized.Common.NSOP1.Independence`. By
  `FirstOrder.Language.CoheirIndep.exists_realize` it does not matter whether the variables of the
  formulas are finite tuples or tuples of any length.
* `FirstOrder.Language.CoheirIndep.trans_left`: left transitivity.
* `FirstOrder.Language.CoheirIndep.exists_fixes_union`: left extension.
* `FirstOrder.Language.CoheirIndep.conjOver`: if `C` is independent from `e, e'` in this sense and
  `e`, `e'` have the same type over `M`, then they have the same type over `M ∪ C`.
* `FirstOrder.Language.CoheirIndep.exists_realizesLimit`: the types that are finitely satisfiable in
  `M` are the restrictions of the limit types of ultrafilters that are concentrated on tuples from
  `M`. In particular each type over a model `M` is given by such an ultrafilter
  (`FirstOrder.Language.exists_ultrafilter_of_isModelSet`).
* `FirstOrder.Language.coheirIndep_entries_of_forall_lt`: if the type of each member of a family
  over `M` and the earlier members is finitely satisfiable in `M`, then so is the type of a later
  part over `M` and an earlier part.
* `FirstOrder.Language.IsCoheirSeq M a`: a **coheir sequence** over `M`, that is, a sequence that is
  indiscernible over `M` such that the type of `aᵢ` over `M` and the earlier members is finitely
  satisfiable in `M`. Each type over a model has such a sequence
  (`FirstOrder.Language.exists_isCoheirSeq`).
* `FirstOrder.Language.IsIndiscernibleSeq.union_of_coheirIndep`: if a sequence is indiscernible over
  `M ∪ D` and the type of `C` over `M`, `D` and the sequence is finitely satisfiable in `M`, then
  the sequence is indiscernible over `M ∪ D ∪ C`.

Left extension is usually proved by compactness. Here it follows from a lemma on limit types,
`FirstOrder.Language.exists_ultrafilter_realizesLimit`: a filter on the set of all tuples that is
compatible with the type of `a` over `B` can be extended to an ultrafilter whose limit type over `B`
is the type of `a`.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set Filter

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {M A A' B C : Set 𝕄}
  {γ : Type u₁} {δ : Type u₂}

/-! ### Finitely satisfiable types -/

variable (L 𝕄) in
/-- A formula with parameters is small in this sense over `M` if it has no solution in `M`. -/
def coheirSmall : SmallnessNotion L 𝕄 := fun M n _ φ b =>
  ¬ ∃ a : Fin n → 𝕄, (∀ i, a i ∈ M) ∧ φ.Realize (Sum.elim a b)

variable (L) in
/-- The type of `A` over `M ∪ B` is **finitely satisfiable** in `M`: each formula `φ(x; b)` with
parameters from `M ∪ B` that is true for a tuple from `A` is true for a tuple from `M`. -/
abbrev CoheirIndep (M A B : Set 𝕄) : Prop := IndepOf (coheirSmall L 𝕄) M A B

/-- An automorphism maps solutions in `M` to solutions in the image of `M`. -/
theorem coheirSmall_isInvariant : (coheirSmall L 𝕄).IsInvariant := by
  rintro σ C n m φ b hb ⟨a, ha, hφ⟩
  choose a' ha' haa' using ha
  obtain rfl : σ ∘ a' = a := funext haa'
  rw [← Sum.comp_elim, ← σ.sameType _ φ] at hφ
  exact hb ⟨a', ha', hφ⟩

/-- If a formula has a solution in `M` and implies a finite disjunction, then one of the formulas of
the disjunction has a solution in `M`. -/
theorem coheirSmall_isIdealAt (M : Set 𝕄) : (coheirSmall L 𝕄).IsIdealAt M := by
  rintro n m φ b r N K ψ f d hd h ⟨a, ha, hφ⟩
  obtain ⟨l, hl⟩ := h a hφ
  exact hd l ⟨a ∘ f l, fun i => ha _, hl⟩

/-- The type of a tuple over a model `M` is finitely satisfiable in `M`. -/
theorem coheirIndep_empty (M : Set 𝕄) [IsModelSet L M] (A : Set 𝕄) : L.CoheirIndep M A ∅ :=
  fun _ _ φ _ _ _ hb hφ => not_not.2 (IsModelSet.exists_realize φ (by simpa using hb) hφ)

/-- The type of a tuple from `M` over any set is finitely satisfiable in `M`. -/
theorem coheirIndep_base_left (M B : Set 𝕄) : L.CoheirIndep M M B :=
  fun _ _ _ a _ ha _ hφ => not_not.2 ⟨a, ha, hφ⟩

namespace CoheirIndep

/-- The definition uses formulas in finitely many variables. The same is true for a formula
`φ(x; b)` where `x` and `b` are tuples of any length: if it is true for a tuple from `A`, then it is
true for a tuple from `M`. -/
theorem exists_realize (h : L.CoheirIndep M A B) (φ : L.Formula (γ ⊕ δ)) {a : γ → 𝕄} {b : δ → 𝕄}
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ M ∪ B) (hφ : φ.Realize (Sum.elim a b)) :
    ∃ a' : γ → 𝕄, (∀ i, a' i ∈ M) ∧ φ.Realize (Sum.elim a' b) := by
  rcases isEmpty_or_nonempty γ with hγ | ⟨⟨i₀⟩⟩
  · exact ⟨a, hγ.elim, hφ⟩
  obtain ⟨n, m, f, g, φ', hf, -, h'⟩ := φ.exists_fin_sum
  -- `M` contains an element `y`; the variables that do not occur in `φ` get this value
  obtain ⟨y, hy, -⟩ := not_not.1 (h (n := 1) (m := 0) ⊤ (fun _ => a i₀) Fin.elim0 (fun _ => ha i₀)
    (fun i => i.elim0) (Formula.realize_top.2 trivial))
  obtain ⟨x, hx, hxφ⟩ := not_not.1 (h φ' _ _ (fun i => ha (f i)) (fun i => hb (g i))
    ((h' 𝕄 a b).1 hφ))
  refine ⟨Function.extend f x fun _ => y 0, fun i => ?_, by rwa [h', Function.extend_comp hf]⟩
  by_cases hi : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [hf.extend_apply]
    exact hx j
  · rw [Function.extend_apply' _ _ _ hi]
    exact hy 0

/-- **Left transitivity.** -/
theorem trans_left (h : L.CoheirIndep M A B) (h' : L.CoheirIndep M A' (A ∪ B)) :
    L.CoheirIndep M (A ∪ A') B := by
  classical
  intro n m φ a b ha hb hφ
  refine not_not.2 ?_
  -- the variables `x` of `φ(x; b)` are divided into a part `x₁` for `A` and a part `x₂` for `A'`
  let s : Set (Fin n) := {i | a i ∈ A}
  let e : Fin n ≃ s ⊕ ↥sᶜ := (Equiv.Set.sumCompl s).symm
  have ha' : Sum.elim (fun i : s => a i) (fun i : ↥sᶜ => a i) ∘ e = a := by
    refine (_root_.Equiv.comp_symm_eq _ _ _).2 (funext fun i => ?_)
    rcases i with i | i <;> rfl
  -- the same formula as a formula `φ₁(x₁; x₂, b)` and as a formula `φ₂(x₂; x₁, b)`
  let φ₁ : L.Formula (s ⊕ (↥sᶜ ⊕ Fin m)) :=
    φ.relabel (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) ∘ e) (Sum.inr ∘ Sum.inr))
  let φ₂ : L.Formula (↥sᶜ ⊕ (s ⊕ Fin m)) :=
    φ.relabel (Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl ∘ e) (Sum.inr ∘ Sum.inr))
  have h₁ (x₁ : s → 𝕄) (x₂ : ↥sᶜ → 𝕄) : φ₁.Realize (Sum.elim x₁ (Sum.elim x₂ b)) ↔
      φ.Realize (Sum.elim (Sum.elim x₁ x₂ ∘ e) b) := by
    simp only [φ₁, Formula.realize_relabel, Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inr,
      Sum.elim_comp_inl]
  have h₂ (x₁ : s → 𝕄) (x₂ : ↥sᶜ → 𝕄) : φ₂.Realize (Sum.elim x₂ (Sum.elim x₁ b)) ↔
      φ.Realize (Sum.elim (Sum.elim x₁ x₂ ∘ e) b) := by
    simp only [φ₂, Formula.realize_relabel, Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inr,
      Sum.elim_comp_inl]
  -- first we replace the part from `A'`, then the part from `A`
  obtain ⟨x₂, hx₂, hφ₂⟩ := h'.exists_realize φ₂ (a := fun i : ↥sᶜ => a i)
    (b := Sum.elim (fun i : s => a i) b) (fun i => (ha i).resolve_left i.2) (by
      rintro (i | i)
      · exact .inr (.inl i.2)
      · exact (hb i).imp_right .inr) ((h₂ _ _).2 (by rwa [ha']))
  obtain ⟨x₁, hx₁, hφ₁⟩ := h.exists_realize φ₁ (a := fun i : s => a i) (b := Sum.elim x₂ b)
    (fun i => i.2) (by
      rintro (i | i)
      · exact .inl (hx₂ i)
      · exact hb i) ((h₁ _ _).2 ((h₂ _ _).1 hφ₂))
  refine ⟨_, fun i => ?_, (h₁ _ _).1 hφ₁⟩
  rcases h : e i with j | j
  · simpa [h] using hx₁ j
  · simpa [h] using hx₂ j

/-- The base may be added on the left side. -/
theorem union_base_left (h : L.CoheirIndep M A B) : L.CoheirIndep M (M ∪ A) B :=
  union_comm A M ▸ h.trans_left (coheirIndep_base_left M _)

/-- A type that is finitely satisfiable in `M` is the restriction of the limit type of an
ultrafilter that is concentrated on tuples from `M`. -/
theorem exists_realizesLimit {a : γ → 𝕄} (h : L.CoheirIndep M (range a) B) :
    ∃ 𝒰 : Ultrafilter (γ → 𝕄), (∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M) ∧
      L.RealizesLimit 𝒰 (M ∪ B) a := by
  obtain ⟨𝒰, h𝒰, ha⟩ := exists_ultrafilter_realizesLimit (L := L) (B := M ∪ B) (a := a)
    (𝓕 := 𝓟 {x : γ → 𝕄 | ∀ i, x i ∈ M}) fun φ hφ => by
      obtain ⟨x, hx, hxφ⟩ := h.exists_realize φ (fun i => mem_range_self i) (fun i => i.2) hφ
      exact frequently_principal.2 ⟨x, hx, hxφ⟩
  exact ⟨𝒰, le_principal_iff.1 h𝒰, ha⟩

end CoheirIndep

variable (L M) in
/-- The type of a tuple over a model `M` is the limit type of an ultrafilter that is concentrated on
tuples from `M`. -/
theorem exists_ultrafilter_of_isModelSet [IsModelSet L M] (a : γ → 𝕄) :
    ∃ 𝒰 : Ultrafilter (γ → 𝕄), (∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M) ∧ L.RealizesLimit 𝒰 M a := by
  simpa only [union_empty] using (coheirIndep_empty (L := L) M (range a)).exists_realizesLimit

/-- If `𝒰` is concentrated on tuples from `M`, then its limit type is finitely satisfiable in
`M`. -/
theorem RealizesLimit.coheirIndep {𝒰 : Ultrafilter (γ → 𝕄)} {a : γ → 𝕄}
    (h : L.RealizesLimit 𝒰 (M ∪ B) a) (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M) :
    L.CoheirIndep M (range a) B := by
  intro n m φ a' b ha' hb hφ
  choose f hf using ha'
  obtain rfl : a ∘ f = a' := funext hf
  have hf' (x : γ → 𝕄) : (φ.relabel (Sum.map f id)).Realize (Sum.elim x b) ↔
      φ.Realize (Sum.elim (x ∘ f) b) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  obtain ⟨x, hx, hxM⟩ := (((h _ b hb).1 ((hf' a).2 hφ)).and h𝒰).exists
  exact not_not.2 ⟨x ∘ f, fun i => hxM _, (hf' x).1 hx⟩

/-- Let `N` be the union of an increasing sequence of sets `P₀, P₁, …`. If for each `k` the tuple
`a` is conjugate over `Pₖ ∪ B` to a tuple from `N`, then its type over `N ∪ B` is finitely
satisfiable in `N`. -/
theorem coheirIndep_iUnion {P : ℕ → Set 𝕄} (hP : Monotone P) {a : γ → 𝕄}
    (h : ∀ k, ∃ a' : γ → 𝕄, (∀ i, a' i ∈ ⋃ k, P k) ∧ L.ConjOver (P k ∪ B) a a') :
    L.CoheirIndep (⋃ k, P k) (range a) B := by
  intro n m φ c b hc hb hφ hsmall
  choose i hi using hc
  obtain rfl : a ∘ i = c := funext hi
  obtain ⟨k, hk⟩ := exists_forall_mem_of_monotone (P := fun k => P k ∪ B)
    (fun _ _ hkl => union_subset_union_left B (hP hkl)) (by simpa only [← iUnion_union] using hb)
  obtain ⟨a', ha', haa'⟩ := h k
  exact hsmall ⟨a' ∘ i, fun j => ha' _, ((haa'.comp i).realize_iff φ hk).1 hφ⟩

/-- Suppose that the type of each member `a i` with `i ∈ s` over `M` and all earlier members of the
family `a` is finitely satisfiable in `M`. If all elements of `t` are smaller than all elements of
`s`, then the type of the members with indices in `s` over `M` and the members with indices in `t`
is finitely satisfiable in `M`. -/
theorem coheirIndep_entries_of_forall_lt {I : Type*} [LinearOrder I] {a : I → γ → 𝕄} {s t : Set I}
    (h : ∀ i ∈ s, L.CoheirIndep M (range (a i)) (entries a (Iio i)))
    (hst : ∀ i ∈ s, ∀ j ∈ t, j < i) : L.CoheirIndep M (entries a s) (entries a t) := by
  classical
  refine IndepOf.entries_left fun F hF hfin => ?_
  obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
  induction F using Finset.induction_on_max with
  | empty => simpa using (coheirIndep_base_left M _).mono_left (empty_subset M)
  | insert m F hm ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hF
    rw [Finset.coe_insert, entries_insert, union_comm]
    refine CoheirIndep.trans_left (ih hF.2 F.finite_toSet) ((h m hF.1).mono_right ?_)
    rw [← entries_union]
    exact entries_mono (union_subset hm (hst m hF.1))

namespace CoheirIndep

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- **Left extension.** If the type of `C` over `M ∪ B` is finitely satisfiable in the model `M`,
then each small set `A` has a copy over `M ∪ C` such that the type of both together over `M ∪ B` is
finitely satisfiable in `M`. -/
theorem exists_fixes_union [IsModelSet L M] [SmallerThan κ M] [SmallerThan κ B] [SmallerThan κ C]
    (h : L.CoheirIndep M C B) (A : Set 𝕄) [SmallerThan κ A] :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ C) ∧ L.CoheirIndep M (σ '' A ∪ C) B := by
  -- `C` realizes the limit type over `M ∪ B` of an ultrafilter `𝒰` that is concentrated on `M`
  obtain ⟨𝒰, h𝒰, hC⟩ := exists_realizesLimit (L := L) (M := M) (B := B) (a := ((↑) : C → 𝕄))
    (by rwa [Subtype.range_coe])
  -- `𝒰` is the image of an ultrafilter `𝒱`, concentrated on `M`, whose limit type over `M` is the
  -- type of `A, C`
  obtain ⟨𝒱, h𝒱, hAC⟩ := exists_ultrafilter_realizesLimit (L := L) (B := M)
    (a := Sum.elim ((↑) : A → 𝕄) ((↑) : C → 𝕄))
    (𝓕 := comap (fun x => x ∘ Sum.inr) 𝒰 ⊓ 𝓟 {x | ∀ i, x i ∈ M}) fun θ hθ H => by
      let θ' : L.Formula (A ⊕ (C ⊕ M)) := θ.relabel (_root_.Equiv.sumAssoc A C M)
      have hθ' (x : A → 𝕄) (z : C → 𝕄) : θ'.Realize (Sum.elim x (Sum.elim z Subtype.val)) ↔
          θ.Realize (Sum.elim (Sum.elim x z) Subtype.val) := by
        rw [Formula.realize_relabel]
        exact iff_of_eq (congrArg θ.Realize (funext fun i => by rcases i with (i | i) | i <;> rfl))
      have : Nonempty (A → 𝕄) := ⟨(↑)⟩
      obtain ⟨χ, hχ⟩ := θ'.exists_realize_iff_exists (𝕄 := 𝕄)
      -- for almost all `z` the formula `θ(x, z)` has a solution, and then it has one in `M`
      have hz := (hC.realize_iff χ (b := ((↑) : M → 𝕄)) fun i => .inl i.2).1
        ((hχ _).2 ⟨(↑), (hθ' _ _).2 hθ⟩)
      rw [eventually_inf_principal, eventually_comap] at H
      obtain ⟨z, ⟨hzM, hz⟩, hzθ⟩ := ((h𝒰.and hz).and H).exists
      obtain ⟨x, hx⟩ := (hχ _).1 hz
      obtain ⟨x', hx', hxθ⟩ := (coheirIndep_empty M (range x)).exists_realize θ'
        (fun i => mem_range_self i) (by
          rintro (i | i)
          · exact .inl (hzM i)
          · exact .inl i.2) hx
      exact hzθ (Sum.elim x' z) rfl (by
        rintro (i | i)
        · exact hx' i
        · exact hzM i) ((hθ' x' z).1 hxθ)
  have h𝒱M : ∀ᶠ x : A ⊕ C → 𝕄 in 𝒱, ∀ i, x i ∈ M := le_principal_iff.1 (h𝒱.trans inf_le_right)
  have h𝒱𝒰 : 𝒱.map (fun x => x ∘ Sum.inr) = 𝒰 :=
    Ultrafilter.eq_of_le (map_le_iff_le_comap.2 (h𝒱.trans inf_le_left))
  -- take a realization of the limit type of `𝒱` over `M ∪ B`; its second part is conjugate to `C`
  -- over `M ∪ B`, so we may assume that it is `C`
  obtain ⟨d, hd⟩ := FirstOrder.Language.exists_realizesLimit L 𝒱 (M ∪ B)
  obtain ⟨τ, hτ, hτC⟩ := (h𝒱𝒰 ▸ hd.comp Sum.inr).conjOver hC
  have hd' := hd.image hτ
  obtain ⟨σ, hσ, hσd⟩ := hAC.conjOver (hd'.mono subset_union_left)
  have h₁ (x : A) : σ x = τ (d (.inl x)) := congr_fun hσd (.inl x)
  have h₂ (x : C) : τ (d (.inr x)) = x := congr_fun hτC x
  refine ⟨σ, hσ.union fun x hx => (congr_fun hσd (.inr ⟨x, hx⟩)).trans (h₂ ⟨x, hx⟩),
    (hd'.coheirIndep h𝒱M).mono_left ?_⟩
  rintro _ (⟨x, hx, rfl⟩ | hx)
  · exact ⟨.inl ⟨x, hx⟩, (h₁ ⟨x, hx⟩).symm⟩
  · exact ⟨.inr ⟨_, hx⟩, h₂ ⟨_, hx⟩⟩

/-- Suppose that the type of `C` over `M`, `e`, `e'` is finitely satisfiable in `M`. If `e` and `e'`
are conjugate over `M`, then they are conjugate over `M ∪ C`. -/
theorem conjOver [SmallerThan κ M] [SmallerThan κ C] [SmallerThan κ γ] {e e' : γ → 𝕄}
    (h : L.CoheirIndep M C (range e ∪ range e')) (he : L.ConjOver M e e') :
    L.ConjOver (M ∪ C) e e' := by
  refine conjOver_of_forall_realize fun n m φ f d hd hφ => ?_
  by_contra hφ'
  -- the formula `φ(e; y) ∧ ¬ φ(e'; y)` is true for `d`, so it has a solution `y` in `M`
  let ψ : L.Formula (Fin m ⊕ (Fin n ⊕ Fin n)) :=
    φ.relabel (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl) ⊓
      (φ.relabel (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl)).not
  have hψ (y : Fin m → 𝕄) : ψ.Realize (Sum.elim y (Sum.elim (e ∘ f) (e' ∘ f))) ↔
      φ.Realize (Sum.elim (e ∘ f) y) ∧ ¬ φ.Realize (Sum.elim (e' ∘ f) y) := by
    simp only [ψ, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel, Sum.comp_elim,
      ← Function.comp_assoc, Sum.elim_comp_inr, Sum.elim_comp_inl]
  obtain ⟨y, hy, hyψ⟩ := h.union_base_left.exists_realize ψ hd (by
    rintro (i | i)
    · exact .inr (.inl ⟨f i, rfl⟩)
    · exact .inr (.inr ⟨f i, rfl⟩)) ((hψ d).2 ⟨hφ, hφ'⟩)
  exact ((hψ y).1 hyψ).2 (((he.comp f).realize_iff φ hy).1 ((hψ y).1 hyψ).1)

/-- The same with an additional set `D`: suppose that the type of `C` over `M`, `e`, `e'` and `D` is
finitely satisfiable in `M`. If `e` and `e'` are conjugate over `M ∪ D`, then they are conjugate
over `M ∪ C ∪ D`. -/
theorem conjOver_union [SmallerThan κ M] [SmallerThan κ C] [SmallerThan κ γ] {D : Set 𝕄}
    [SmallerThan κ D] {e e' : γ → 𝕄} (h : L.CoheirIndep M C (range e ∪ range e' ∪ D))
    (he : L.ConjOver (M ∪ D) e e') : L.ConjOver (M ∪ C ∪ D) e e' := by
  rw [← Subtype.range_coe (s := D), ← conjOver_sumElim_iff] at he ⊢
  refine CoheirIndep.conjOver (h.mono_right ?_) he
  simp only [Sum.elim_range, Subtype.range_coe]
  grind

end CoheirIndep

/-! ### Sequences -/

section Monster

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ M]
  [SmallerThan κ γ]

include κ

/-- Suppose that the sequence `y` is indiscernible over `M ∪ D`, and that the type of `C` over `M`,
`D` and `y` is finitely satisfiable in `M`. Then `y` is indiscernible over `M ∪ D ∪ C`. -/
theorem IsIndiscernibleSeq.union_of_coheirIndep {D : Set 𝕄} [SmallerThan κ C] [SmallerThan κ D]
    {y : ℕ → γ → 𝕄} (hy : L.IsIndiscernibleSeq (M ∪ D) y)
    (h : L.CoheirIndep M C (D ∪ entries y univ)) : L.IsIndiscernibleSeq (M ∪ (D ∪ C)) y := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_
  have hsub (g : Fin n → ℕ) : range (fun x : Fin n × γ => y (g x.1) x.2) ⊆ entries y univ :=
    range_subset_iff.2 fun x => apply_mem_entries (mem_univ _) _
  have h₁ := CoheirIndep.conjOver_union (h.mono_right (union_subset
    ((union_subset (hsub f) (hsub f')).trans subset_union_right) subset_union_left))
    (conjOver_iff_sameTypeOver.2 (isIndiscernibleSeq_iff_sameTypeOver.1 hy n f f' hf hf'))
  exact (h₁.mono (by rw [union_comm D, union_assoc])).sameTypeOver

/-- Let `e` and `c` be finite sequences in which the type of each member over `M` and the earlier
ones is finitely satisfiable in `M`. Then there are copies of both sequences over `M` such that the
sequence of the pairs has the same property. -/
theorem exists_fixes_coheirIndep_union {e c : ℕ → γ → 𝕄} (N : ℕ)
    (he : ∀ i < N, L.CoheirIndep M (range (e i)) (entries e (Iio i)))
    (hc : ∀ i < N, L.CoheirIndep M (range (c i)) (entries c (Iio i))) :
    ∃ σ τ : 𝕄 ≃[L] 𝕄, σ.Fixes M ∧ τ.Fixes M ∧ ∀ i < N,
      L.CoheirIndep M (range (σ ∘ e i) ∪ range (τ ∘ c i))
        (σ '' entries e (Iio i) ∪ τ '' entries c (Iio i)) := by
  induction N with
  | zero => exact ⟨.refl L 𝕄, .refl L 𝕄, .refl M, .refl M, by simp⟩
  | succ N ih =>
    obtain ⟨σ, τ, hσ, hτ, h⟩ := ih (fun i hi => he i (by omega)) fun i hi => hc i (by omega)
    -- first we move the next member of the first sequence, then that of the second one
    obtain ⟨ρ, hρ, hρe⟩ := ((he N N.lt_succ_self).image_of_fixes coheirSmall_isInvariant hσ
      ).exists_fixes (coheirSmall_isIdealAt M) (τ '' entries c (Iio N))
    obtain ⟨ρ', hρ', hρc⟩ := ((hc N N.lt_succ_self).image_of_fixes coheirSmall_isInvariant hτ
      ).exists_fixes (coheirSmall_isIdealAt M) (σ '' entries e (Iio N) ∪ ρ '' (σ '' range (e N)))
    have h₁ : ∀ x ∈ entries e (Iio N), ρ (σ x) = σ x := fun x hx =>
      hρ _ (.inr (mem_image_of_mem _ hx))
    have h₂ : ∀ x ∈ entries c (Iio N), ρ' (τ x) = τ x := fun x hx =>
      hρ' _ (.inr (mem_image_of_mem _ hx))
    refine ⟨ρ.comp σ, ρ'.comp τ, (hρ.mono subset_union_left).comp hσ,
      (hρ'.mono subset_union_left).comp hτ, fun i hi => ?_⟩
    have hi' := Iio_subset_Iio (Nat.lt_succ_iff.1 hi)
    rw [show ρ.comp σ '' entries e (Iio i) = σ '' entries e (Iio i) from
        image_congr fun x hx => h₁ x (entries_mono hi' hx),
      show ρ'.comp τ '' entries c (Iio i) = τ '' entries c (Iio i) from
        image_congr fun x hx => h₂ x (entries_mono hi' hx)]
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
    · convert h i hi using 3
      · exact funext fun k => h₁ _ (apply_mem_entries hi k)
      · exact funext fun k => h₂ _ (apply_mem_entries hi k)
    · rw [range_comp, range_comp, Equiv.image_comp, Equiv.image_comp]
      refine CoheirIndep.trans_left hρe (hρc.mono_right ?_)
      rintro x (hx | hx | hx)
      exacts [.inr (.inr hx), .inr (.inl hx), .inl hx]

/-- Let `e` and `c` be finite sequences in which the type of each member over `M` and the earlier
ones is finitely satisfiable in `M`, and let `eᵢ` and `cᵢ` be conjugate over `M` for each `i`. Then
there are copies `e'` and `c'` of both sequences over `M` such that `e'ᵢ` and `c'ᵢ` are conjugate
over `M` and all later members of `e'` and `c'`. -/
theorem exists_fixes_conjOver_entries_Ioo {e c : ℕ → γ → 𝕄} (N : ℕ)
    (he : ∀ i < N, L.CoheirIndep M (range (e i)) (entries e (Iio i)))
    (hc : ∀ i < N, L.CoheirIndep M (range (c i)) (entries c (Iio i)))
    (hec : ∀ i < N, L.ConjOver M (e i) (c i)) :
    ∃ σ τ : 𝕄 ≃[L] 𝕄, σ.Fixes M ∧ τ.Fixes M ∧ ∀ i < N,
      L.ConjOver (M ∪ entries (fun j => Sum.elim (σ ∘ e j) (τ ∘ c j)) (Ioo i N))
        (σ ∘ e i) (τ ∘ c i) := by
  obtain ⟨σ, τ, hσ, hτ, h⟩ := exists_fixes_coheirIndep_union N he hc
  let d (j : ℕ) : γ ⊕ γ → 𝕄 := Sum.elim (σ ∘ e j) (τ ∘ c j)
  have hd (i : ℕ) (hi : i < N) : L.CoheirIndep M (range (d i)) (entries d (Iio i)) := by
    rw [Sum.elim_range]
    refine (h i hi).mono_right ?_
    rintro _ ⟨j, hj, k | k, rfl⟩
    exacts [.inl ⟨_, ⟨j, hj, k, rfl⟩, rfl⟩, .inr ⟨_, ⟨j, hj, k, rfl⟩, rfl⟩]
  refine ⟨σ, τ, hσ, hτ, fun i hi => CoheirIndep.conjOver ?_ ?_⟩
  · have := coheirIndep_entries_of_forall_lt (s := Ioo i N) (t := {i}) (fun j hj => hd j hj.2)
      fun j hj k hk => (mem_singleton_iff.1 hk).trans_lt hj.1
    rwa [entries_singleton, Sum.elim_range] at this
  · exact (ConjOver.symm ⟨σ, hσ, rfl⟩).trans ((hec i hi).trans ⟨τ, hτ, rfl⟩)

end Monster

/-! ### Coheir sequences -/

variable (L) in
/-- The sequence `a₀, a₁, …` is a **coheir sequence** over `M`: it is indiscernible over `M`, and
the type of `aᵢ` over `M` and `a₀, …, aᵢ₋₁` is finitely satisfiable in `M`. -/
structure IsCoheirSeq (M : Set 𝕄) (a : ℕ → γ → 𝕄) : Prop where
  isIndiscernibleSeq : L.IsIndiscernibleSeq M a
  coheirIndep (i : ℕ) : L.CoheirIndep M (range (a i)) (entries a (Iio i))

namespace IsCoheirSeq

variable {a : ℕ → γ → 𝕄}

/-- An automorphism maps coheir sequences to coheir sequences. -/
theorem image (h : L.IsCoheirSeq M a) (σ : 𝕄 ≃[L] 𝕄) :
    L.IsCoheirSeq (σ '' M) fun i => σ ∘ a i where
  isIndiscernibleSeq := h.isIndiscernibleSeq.image σ
  coheirIndep i := by
    rw [range_comp, ← image_entries]
    exact (h.coheirIndep i).image coheirSmall_isInvariant σ

/-- An automorphism that fixes `M` maps coheir sequences over `M` to coheir sequences over `M`. -/
theorem image_of_fixes (h : L.IsCoheirSeq M a) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes M) :
    L.IsCoheirSeq M fun i => σ ∘ a i := by
  simpa only [hσ.image_eq] using h.image σ

/-- A subsequence. -/
theorem comp_strictMono (h : L.IsCoheirSeq M a) {g : ℕ → ℕ} (hg : StrictMono g) :
    L.IsCoheirSeq M fun i => a (g i) where
  isIndiscernibleSeq := h.isIndiscernibleSeq.comp_strictMono hg
  coheirIndep i := (h.coheirIndep (g i)).mono_right <| by
    rw [entries_comp a g]
    exact entries_mono (image_subset_iff.2 fun j hj => hg hj)

/-- The sequence of the subtuples. -/
theorem comp_right (h : L.IsCoheirSeq M a) (f : δ → γ) : L.IsCoheirSeq M fun i => a i ∘ f where
  isIndiscernibleSeq := h.isIndiscernibleSeq.comp_right f
  coheirIndep i := by
    refine ((h.coheirIndep i).mono_left (range_comp_subset_range f (a i))).mono_right ?_
    rintro _ ⟨j, hj, k, rfl⟩
    exact ⟨j, hj, f k, rfl⟩

/-- A tuple of elements of the base may be added to all members of a coheir sequence. -/
theorem sumElim_const (h : L.IsCoheirSeq M a) {e : δ → 𝕄} (he : ∀ i, e i ∈ M) :
    L.IsCoheirSeq M fun i => Sum.elim e (a i) := by
  have he' : range e ⊆ M := range_subset_iff.2 he
  refine ⟨.sumElim_const (by rw [union_eq_self_of_subset_right he']; exact h.isIndiscernibleSeq),
    fun i => (h.coheirIndep i).union_base_left.mono ?_ ?_⟩
  · rw [Sum.elim_range]
    exact union_subset_union_left _ he'
  · rintro _ ⟨j, hj, k | k, rfl⟩
    · exact .inl (he k)
    · exact .inr ⟨j, hj, k, rfl⟩

/-- Later members are independent from earlier members. -/
theorem coheirIndep_entries (h : L.IsCoheirSeq M a) {s t : Set ℕ} (hst : ∀ i ∈ s, ∀ j ∈ t, j < i) :
    L.CoheirIndep M (entries a s) (entries a t) :=
  coheirIndep_entries_of_forall_lt (fun i _ => h.coheirIndep i) hst

/-- The blocks of `N` consecutive members of a coheir sequence form a coheir sequence. -/
theorem blocks (h : L.IsCoheirSeq M a) (N : ℕ) :
    L.IsCoheirSeq M fun j (x : Fin N × γ) => a (j * N + x.1) x.2 where
  isIndiscernibleSeq := h.isIndiscernibleSeq.blocks N
  coheirIndep j := by
    refine (h.coheirIndep_entries (s := Ici (j * N)) (t := Iio (j * N))
      fun i hi i' hi' => lt_of_lt_of_le hi' hi).mono ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, Nat.le_add_right _ _, _, rfl⟩
    · rintro _ ⟨i, hi, x, rfl⟩
      refine .inr ⟨_, (Nat.add_lt_add_left x.1.2 _).trans_le ?_, _, rfl⟩
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right N hi

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- A sequence that arises by extraction from a coheir sequence over a small set `M` is a coheir
sequence over `M`. -/
theorem of_isExtraction [SmallerThan κ M] [SmallerThan κ γ] {D : Set 𝕄} {a' : ℕ → γ → 𝕄}
    (h : L.IsCoheirSeq M a) (h' : L.IsExtraction D a a') (hD : M ⊆ D) : L.IsCoheirSeq M a' := by
  obtain ⟨σ, hσ, ha⟩ := h'.exists_fixes h.isIndiscernibleSeq hD
  obtain rfl : (fun i => σ ∘ a i) = a' := funext ha
  exact h.image_of_fixes hσ

end IsCoheirSeq

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ M]
  [SmallerThan κ γ]

include κ

/-- The Morley sequences over `M` of a limit type of an ultrafilter that is concentrated on tuples
from `M` are coheir sequences. -/
theorem IsLimitSeq.isCoheirSeq {𝒰 : Ultrafilter (γ → 𝕄)} {a : ℕ → γ → 𝕄} (h : L.IsLimitSeq 𝒰 M a)
    (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M) : L.IsCoheirSeq M a :=
  ⟨h.isIndiscernibleSeq h𝒰, fun i => (h i).coheirIndep h𝒰⟩

variable (L M) in
/-- Over a small model each small tuple is the first member of a coheir sequence. -/
theorem exists_isCoheirSeq [IsModelSet L M] (b : γ → 𝕄) : ∃ a, L.IsCoheirSeq M a ∧ a 0 = b := by
  obtain ⟨𝒰, h𝒰, hb⟩ := exists_ultrafilter_of_isModelSet L M b
  obtain ⟨a, ha, ha₀⟩ := exists_isLimitSeq L 𝒰 M hb
  exact ⟨a, ha.isCoheirSeq h𝒰, ha₀⟩

/-- If `e₁` has the same type as `e₀` over the small set `M`, and if its type over `M` and `e₀` is
finitely satisfiable in `M`, then `e₀, e₁` are the first two members of a coheir sequence. -/
theorem CoheirIndep.exists_isCoheirSeq {e₀ e₁ : γ → 𝕄}
    (h : L.CoheirIndep M (range e₁) (range e₀)) (h' : L.ConjOver M e₀ e₁) :
    ∃ a, L.IsCoheirSeq M a ∧ a 0 = e₀ ∧ a 1 = e₁ := by
  obtain ⟨𝒰, h𝒰, h₁⟩ := h.exists_realizesLimit
  -- `e₀` realizes the limit type over `M`, since it is conjugate to `e₁` over `M`
  obtain ⟨σ, hσ, rfl⟩ := h'.symm
  obtain ⟨a, ha, ha₀⟩ := exists_isLimitSeq L 𝒰 M ((h₁.mono subset_union_left).image hσ)
  -- `a₁` and `e₁` realize the limit type over `M` and `e₀`, so they are conjugate
  have h₂ := ha 1
  rw [show Iio 1 = {0} from by ext; simp, entries_singleton, ha₀] at h₂
  obtain ⟨τ, hτ, hτa⟩ := h₂.conjOver h₁
  refine ⟨_, (ha.isCoheirSeq h𝒰).image_of_fixes (hτ.mono subset_union_left), ?_, hτa⟩
  rw [ha₀]
  exact Equiv.fixes_range_iff.1 (hτ.mono subset_union_right)

end FirstOrder.Language
