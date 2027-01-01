module

public import Formalized.P0109.General.Twist.Rigidity
public import Formalized.P0109.General.Twist.Span
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Letters whose twist moves act transitively to first order

Let `K` be a compact group that acts continuously and by isometries on a finite-dimensional real
inner product space `V`, and let `φ : K → V` be a continuous map with `φ (g p g⁻¹) = g φ p` whose
values span `V`. Let finitely many elements `β i` of `K` be given that generate a dense subgroup;
with every element its inverse is among them.

The main result of this file is `exists_letters`. There is a finite sequence `b₁, …, b_N` of these
elements with product `1` such that the following holds. For the sequence `b₁, …, b_N, b₁, …, b_N`
of length `2 N`, every tuple `u` of vectors with

`⟪u I, φ (p I)⟫ = 0` for all sets `I` of indices

is a coboundary. Here `p I` is the product of the elements with an index in `I`, and `u I` is the
value of the cocycle `u` at this product. By `span_twistVec_eq_ker` the directions of the twist
moves span the kernel of the derivative of the product.

The sequence consists of a word that is repeated, and the word contains finitely many given words.
If two places of the sequence carry the same letter, then a word that starts or ends there shows
that `u` has the same value at both places. So `u` comes from a cocycle on the free group with the
generators `β i`. By `exists_eq_sub_of_inner_eq_zero` it is a coboundary.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace P0109.Twist

section Walk

variable {k Γ V X Y : Type*} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
  (ρ : Representation k Γ V)

/-- The value of a cocycle at a word. The word is a list of places; `b x` is the letter at the place
`x`, and `v x` is the value of the cocycle at this letter. -/
def walk (b : X → Γ) (v : X → V) : List X → V
  | [] => 0
  | x :: w => v x + ρ (b x) (walk b v w)

variable (b : X → Γ) (v : X → V)

@[simp] theorem walk_nil : walk ρ b v [] = 0 := rfl

@[simp] theorem walk_cons (x : X) (w : List X) :
    walk ρ b v (x :: w) = v x + ρ (b x) (walk ρ b v w) := rfl

theorem walk_append (w w' : List X) :
    walk ρ b v (w ++ w') = walk ρ b v w + ρ (w.map b).prod (walk ρ b v w') := by
  induction w with
  | nil => simp
  | cons x w ih => simp [ih, add_assoc]

theorem walk_map (f : X → Y) (b : Y → Γ) (v : Y → V) (w : List X) :
    walk ρ b v (w.map f) = walk ρ (b ∘ f) (v ∘ f) w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [ih]

theorem subProd_eq_prod {N : ℕ} (I : Fin N → Prop) [DecidablePred I] (b : Fin N → Γ) :
    subProd I b = (((List.finRange N).filter I).map b).prod := by
  induction N with
  | zero => simp [subProd]
  | succ N ih =>
    rw [subProd_succ, ih, List.finRange_succ, List.filter_cons, List.filter_map]
    by_cases h : I 0 <;> simp [h, Function.comp_def]

theorem wordValue_eq_walk {N : ℕ} (I : Fin N → Prop) [DecidablePred I] (b : Fin N → Γ)
    (v : Fin N → V) : wordValue ρ I b v = walk ρ b v ((List.finRange N).filter I) := by
  induction N with
  | zero => simp [wordValue]
  | succ N ih =>
    rw [wordValue_succ, ih, List.finRange_succ, List.filter_cons, List.filter_map]
    by_cases h : I 0 <;> simp [h, Function.comp_def, walk_map]

end Walk

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ K V} {φ : K → V} {ι : Type*} {β : ι → K}

omit [TopologicalSpace K] [IsTopologicalGroup K] in
/-- The words of the letters `β i` represent all elements of the subgroup that they generate, if the
inverse of every letter is a letter. -/
theorem exists_prod_eq_of_mem_closure (hβ : ∀ i, ∃ j, β j = (β i)⁻¹) {g : K}
    (hg : g ∈ Subgroup.closure (range β)) : ∃ w : List ι, (w.map β).prod = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨[i], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', rfl⟩ := hy
    exact ⟨w ++ w', by simp⟩
  | inv x _ hx =>
    obtain ⟨w, rfl⟩ := hx
    choose j hj using hβ
    refine ⟨w.reverse.map j, ?_⟩
    rw [List.prod_inv_reverse, List.map_map, List.map_reverse, List.map_map]
    congr 2
    exact List.map_congr_left fun i _ => hj i

omit [TopologicalSpace K] [IsTopologicalGroup K] in
theorem prod_mem_closure (w : List ι) : (w.map β).prod ∈ Subgroup.closure (range β) :=
  Subgroup.list_prod_mem _ fun g hg => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    exact Subgroup.subset_closure ⟨i, rfl⟩

omit [IsTopologicalGroup K] in
/-- If the letters generate a dense subgroup, then for every `g` in this subgroup the vectors
`φ (g d)`, `d` a word, span `V`. -/
theorem span_mul_words (hφ : Continuous φ) (hspan : Submodule.span ℝ (range φ) = ⊤)
    (hβ : ∀ i, ∃ j, β j = (β i)⁻¹) (hD : Dense (Subgroup.closure (range β) : Set K)) {g : K}
    (hg : g ∈ Subgroup.closure (range β)) :
    Submodule.span ℝ (range fun w : List ι => φ (g * (w.map β).prod)) = ⊤ := by
  set S := Submodule.span ℝ (range fun w : List ι => φ (g * (w.map β).prod)) with hS
  have h₁ : ∀ d ∈ Subgroup.closure (range β), φ d ∈ S := fun d hd => by
    obtain ⟨w, hw⟩ := exists_prod_eq_of_mem_closure hβ
      ((Subgroup.closure (range β)).mul_mem ((Subgroup.closure (range β)).inv_mem hg) hd)
    exact Submodule.subset_span ⟨w, by simp [hw]⟩
  have h₂ : IsClosed (S : Set V) := S.isClosed_of_finiteDimensional
  rw [← top_le_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have h₃ : IsClosed (φ ⁻¹' S) := h₂.preimage hφ
  exact h₃.closure_subset_iff.2 (fun d hd => h₁ d hd) (hD x)

/-- **Rigidity for words.** Let `v` be a cocycle on the free group with the generators `ι`. If its
value at every word is orthogonal to the value of `φ` at the product of this word, then `v` is a
coboundary. -/
theorem exists_eq_sub_of_walk [CompactSpace K] (hρ : Continuous fun p : K × V => ρ p.1 p.2)
    (hiso : ∀ g x, ‖ρ g x‖ = ‖x‖) (hφ : Continuous φ) (hspan : Submodule.span ℝ (range φ) = ⊤)
    (hβ : ∀ i, ∃ j, β j = (β i)⁻¹) (hD : Dense (Subgroup.closure (range β) : Set K)) {v : ι → V}
    (hv : ∀ w : List ι, ⟪walk ρ β v w, φ (w.map β).prod⟫ = 0) :
    ∃ Y, ∀ i, v i = Y - ρ (β i) Y := by
  -- Two words with the same product have the same value.
  have h₁ : ∀ w w' : List ι, (w.map β).prod = (w'.map β).prod → walk ρ β v w = walk ρ β v w' := by
    intro w w' hw
    refine sub_eq_zero.1 (eq_zero_of_forall_inner_eq_zero
      (span_mul_words hφ hspan hβ hD (prod_mem_closure w)) ?_)
    rintro _ ⟨d, rfl⟩
    have h := hv (w ++ d)
    have h' := hv (w' ++ d)
    rw [walk_append, List.map_append, List.prod_append, inner_add_left] at h h'
    rw [← hw] at h'
    rw [inner_sub_left]
    linarith
  -- So the cocycle is defined on the subgroup that is generated by the letters.
  choose! W hW using fun g (hg : g ∈ Subgroup.closure (range β)) =>
    exists_prod_eq_of_mem_closure hβ hg
  have h₂ : ∀ w : List ι, walk ρ β v (W (w.map β).prod) = walk ρ β v w := fun w =>
    h₁ _ _ (hW _ (prod_mem_closure w))
  have hspan' : Submodule.span ℝ (φ '' (Subgroup.closure (range β) : Set K)) = ⊤ := by
    rw [← top_le_iff, ← span_mul_words hφ hspan hβ hD (Subgroup.one_mem _), Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span ⟨_, prod_mem_closure w, by simp⟩
  obtain ⟨Y, hY⟩ := exists_eq_sub_of_inner_eq_zero (u := fun g => walk ρ β v (W g)) hρ hiso hφ hD
    hspan' (fun g hg h hh => by
      have h₃ := h₂ (W g ++ W h)
      rw [List.map_append, List.prod_append, hW g hg, hW h hh, walk_append, hW g hg] at h₃
      exact h₃)
    (fun g hg => by
      have h := hv (W g)
      rwa [hW g hg] at h)
  refine ⟨Y, fun i => ?_⟩
  have h₄ := hY (β i) (Subgroup.subset_closure ⟨i, rfl⟩)
  have h₅ := h₂ [i]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, walk_cons,
    walk_nil, map_zero, add_zero] at h₅
  rw [← h₅]
  exact h₄

/-! ### Finitely many words suffice -/

/-- The common zeros of a family of linear functionals on a finite-dimensional space are the common
zeros of a finite subfamily. -/
theorem exists_finset_forall_apply_eq_zero {X J : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (f : J → X →ₗ[ℝ] ℝ) :
    ∃ s : Finset J, ∀ x, (∀ j ∈ s, f j x = 0) → ∀ j, f j x = 0 := by
  classical
  obtain ⟨t, ht, hst⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) (range f)).1
    (IsNoetherian.noetherian _)
  choose g hg using fun y : (t : Set (X →ₗ[ℝ] ℝ)) => ht y.2
  refine ⟨Finset.univ.image g, fun x hx j => ?_⟩
  have hj : f j ∈ Submodule.span ℝ (t : Set (X →ₗ[ℝ] ℝ)) :=
    hst ▸ Submodule.subset_span ⟨j, rfl⟩
  have hle : Submodule.span ℝ (t : Set (X →ₗ[ℝ] ℝ)) ≤ LinearMap.ker (LinearMap.applyₗ x) :=
    Submodule.span_le.2 fun y hy => by
      have h := hx (g ⟨y, hy⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rwa [hg ⟨y, hy⟩] at h
  exact hle hj

omit [TopologicalSpace K] [IsTopologicalGroup K] [FiniteDimensional ℝ V] in
/-- The value of a cocycle at a word depends linearly on the values at the letters. -/
theorem exists_linearMap_walk (w : List ι) :
    ∃ f : (ι → V) →ₗ[ℝ] V, ∀ v, f v = walk ρ β v w := by
  induction w with
  | nil => exact ⟨0, fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨LinearMap.proj i + ρ (β i) ∘ₗ f, fun v => by simp [hf]⟩

/-- A word followed by its formal inverse. The letter `j i` is the inverse of the letter `i`. -/
def symmWord (j : ι → ι) (B : List ι) : List ι := B ++ (B.map j).reverse

/-- The product of `symmWord j B` is `1` in every group. -/
theorem prod_symmWord {H : Type*} [Group H] {j : ι → ι} {γ : ι → H} (hj : ∀ i, γ (j i) = (γ i)⁻¹)
    (B : List ι) : ((symmWord j B).map γ).prod = 1 := by
  have h : ((B.map j).map γ) = (B.map γ).map Inv.inv := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun i _ => hj i
  rw [symmWord, List.map_append, List.prod_append, List.map_reverse, h, ← List.prod_inv_reverse,
    mul_inv_cancel]

/-- There is a word `A` such that the conclusions of `exists_eq_sub_of_walk` and `span_mul_words`
hold if one knows the assumptions for the subwords of `A` only. Every letter occurs in `A`, and `A`
consists of a word and its formal inverse. -/
theorem exists_word [Finite ι] [CompactSpace K] (hρ : Continuous fun p : K × V => ρ p.1 p.2)
    (hiso : ∀ g x, ‖ρ g x‖ = ‖x‖) (hφ : Continuous φ) (hspan : Submodule.span ℝ (range φ) = ⊤)
    {j : ι → ι} (hj : ∀ i, β (j i) = (β i)⁻¹) (hD : Dense (Subgroup.closure (range β) : Set K)) :
    ∃ (B A : List ι), A = symmWord j B ∧ (∀ i, i ∈ A) ∧
      (∀ v : ι → V, (∀ d : List ι, d.Sublist A → ⟪walk ρ β v d, φ (d.map β).prod⟫ = 0) →
        ∃ Y, ∀ i, v i = Y - ρ (β i) Y) ∧
      ∀ i, ∀ x : V, (∀ d : List ι, d.Sublist A → ⟪x, φ (β i * (d.map β).prod)⟫ = 0) →
        x = 0 := by
  classical
  cases nonempty_fintype ι
  have hβ : ∀ i, ∃ j, β j = (β i)⁻¹ := fun i => ⟨j i, hj i⟩
  choose f hf using exists_linearMap_walk (ρ := ρ) (β := β)
  obtain ⟨W, hW⟩ := exists_finset_forall_apply_eq_zero fun w : List ι =>
    (innerₗ V (φ (w.map β).prod)) ∘ₗ f w
  choose W' hW' using fun i => exists_finset_forall_apply_eq_zero fun w : List ι =>
    innerₗ V (φ (β i * (w.map β).prod))
  -- The word `B` contains all these words and all letters.
  let T : Finset (List ι) := W ∪ Finset.univ.biUnion W' ∪ Finset.univ.image fun i => [i]
  have hT : ∀ d ∈ T, d.Sublist T.toList.flatten := fun d hd =>
    List.sublist_flatten_of_mem (Finset.mem_toList.2 hd)
  have hA : ∀ d ∈ T, d.Sublist (symmWord j T.toList.flatten) := fun d hd =>
    (hT d hd).trans (List.sublist_append_left _ _)
  refine ⟨T.toList.flatten, _, rfl, fun i => ?_, fun v hv => ?_, fun i x hx => ?_⟩
  · exact (hA [i] (by simp [T])).subset (List.mem_singleton.2 rfl)
  · refine exists_eq_sub_of_walk hρ hiso hφ hspan hβ hD fun w => ?_
    have h := hW v (fun d hd => by
      have h := hv d (hA d (by simp [T, hd]))
      rw [LinearMap.comp_apply, hf, innerₗ_apply_apply, real_inner_comm]
      exact h) w
    rwa [LinearMap.comp_apply, hf, innerₗ_apply_apply, real_inner_comm] at h
  · refine eq_zero_of_forall_inner_eq_zero (span_mul_words hφ hspan hβ hD
      (Subgroup.subset_closure ⟨i, rfl⟩)) ?_
    rintro _ ⟨w, rfl⟩
    have h := hW' i x (fun d hd => by
      have h := hx d (hA d (by
        simp only [T, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inl (Or.inr ⟨i, Finset.mem_univ i, hd⟩)))
      rw [innerₗ_apply_apply, real_inner_comm]
      exact h) w
    rwa [innerₗ_apply_apply, real_inner_comm] at h

/-! ### The configuration -/

omit [TopologicalSpace K] [IsTopologicalGroup K] [FiniteDimensional ℝ V] in
theorem inner_map_map_of_norm (hiso : ∀ g x, ‖ρ g x‖ = ‖x‖) (g : K) (x y : V) :
    ⟪ρ g x, ρ g y⟫ = ⟪x, y⟫ :=
  LinearIsometry.inner_map_map (⟨ρ g, hiso g⟩ : V →ₗᵢ[ℝ] V) x y

omit [TopologicalSpace K] [IsTopologicalGroup K] [FiniteDimensional ℝ V] in
/-- Let the letters `β (c k)` be written at the places `k` of the list `P₁ ++ P₂ ++ P₃`, such that
the words at `P₁` and `P₂` are `A` and the word at `P₃` has the subword `A`. Let `u` be a cocycle on
the free group with the places as generators. If the value of `u` at every subword is orthogonal to
the value of `φ` at its product, then `u` is a coboundary. -/
theorem exists_eq_sub_of_places {P : Type*} (hiso : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hφρ : ∀ g p, φ (g * p * g⁻¹) = ρ g (φ p)) {A : List ι} (hA : ∀ i, i ∈ A)
    (hA₁ : ∀ v : ι → V, (∀ d : List ι, d.Sublist A → ⟪walk ρ β v d, φ (d.map β).prod⟫ = 0) →
      ∃ Y, ∀ i, v i = Y - ρ (β i) Y)
    (hA₂ : ∀ i, ∀ x : V, (∀ d : List ι, d.Sublist A → ⟪x, φ (β i * (d.map β).prod)⟫ = 0) → x = 0)
    {c : P → ι} {P₁ P₂ P₃ : List P} (h₁ : P₁.map c = A) (h₂ : P₂.map c = A)
    (h₃ : A.Sublist (P₃.map c)) {u : P → V}
    (hu : ∀ w : List P, w.Sublist (P₁ ++ P₂ ++ P₃) →
      ⟪walk ρ (β ∘ c) u w, φ (w.map (β ∘ c)).prod⟫ = 0) :
    ∃ Y, ∀ k ∈ P₁ ++ P₂ ++ P₃, u k = Y - ρ (β (c k)) Y := by
  -- Two places with the same letter before `P₃`.
  have h₄ : ∀ k ∈ P₁ ++ P₂, ∀ k' ∈ P₁ ++ P₂, c k = c k' → u k = u k' := by
    intro k hk k' hk' hkk'
    refine sub_eq_zero.1 (hA₂ (c k) _ fun d hd => ?_)
    obtain ⟨w, hw, rfl⟩ := List.sublist_map_iff.1 (hd.trans h₃)
    have h := hu ([k] ++ w) ((List.singleton_sublist.2 hk).append hw)
    have h' := hu ([k'] ++ w) ((List.singleton_sublist.2 hk').append hw)
    simp only [walk_append, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, walk_cons, walk_nil, map_zero, add_zero,
      Function.comp_apply, inner_add_left, ← hkk'] at h h'
    rw [List.map_map, inner_sub_left]
    linarith
  -- Two places with the same letter after `P₁`.
  have h₅ : ∀ k ∈ P₂ ++ P₃, ∀ k' ∈ P₂ ++ P₃, c k = c k' → u k = u k' := by
    intro k hk k' hk' hkk'
    refine sub_eq_zero.1 (hA₂ (c k) _ fun d hd => ?_)
    obtain ⟨w, hw, rfl⟩ := List.sublist_map_iff.1 (h₁ ▸ hd)
    have h := hu (w ++ [k]) (List.append_assoc _ _ _ ▸ hw.append (List.singleton_sublist.2 hk))
    have h' := hu (w ++ [k']) (List.append_assoc _ _ _ ▸ hw.append (List.singleton_sublist.2 hk'))
    simp only [walk_append, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, walk_cons, walk_nil, map_zero, add_zero,
      Function.comp_apply, inner_add_left, ← hkk'] at h h'
    rw [List.map_map, ← inner_map_map_of_norm hiso (w.map (β ∘ c)).prod, ← hφρ, map_sub,
      inner_sub_left, ← mul_assoc, mul_inv_cancel_right]
    linarith
  -- The values depend only on the letters.
  have h₆ : ∀ i, ∃ k ∈ P₂, c k = i := fun i => List.mem_map.1 (h₂ ▸ hA i)
  choose k hk hck using h₆
  have h₇ : ∀ l ∈ P₁ ++ P₂ ++ P₃, u l = u (k (c l)) := by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact h₄ l hl _ (List.mem_append_right _ (hk _)) (hck _).symm
    · exact h₅ l (List.mem_append_right _ hl) _ (List.mem_append_left _ (hk _)) (hck _).symm
  have h₈ : ∀ w : List P, w ⊆ P₁ ++ P₂ ++ P₃ →
      walk ρ β (fun i => u (k i)) (w.map c) = walk ρ (β ∘ c) u w := by
    intro w hw
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [List.map_cons, walk_cons, walk_cons, ih fun _ hy => hw (List.mem_cons_of_mem _ hy),
        ← h₇ x (hw List.mem_cons_self)]
      rfl
  obtain ⟨Y, hY⟩ := hA₁ (fun i => u (k i)) fun d hd => by
    obtain ⟨w, hw, rfl⟩ := List.sublist_map_iff.1 (h₁ ▸ hd)
    have hw' : w.Sublist (P₁ ++ P₂ ++ P₃) :=
      (hw.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    rw [h₈ w hw'.subset, List.map_map]
    exact hu w hw'
  exact ⟨Y, fun l hl => (h₇ l hl).trans (hY (c l))⟩

omit [FiniteDimensional ℝ V] in
theorem nondegenerate_innerₗ : (innerₗ V : LinearMap.BilinForm ℝ V).Nondegenerate :=
  ⟨fun x h => inner_self_eq_zero.1 (h x), fun x h => inner_self_eq_zero.1 (h x)⟩

theorem filter_mem_eq_of_sublist {P : Type*} [DecidableEq P] {w l : List P} (h : w.Sublist l)
    (hl : l.Nodup) : l.filter (· ∈ w) = w := by
  induction h with
  | slnil => rfl
  | cons a h ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    rw [List.filter_cons_of_neg (by simpa using fun h' => ha (h.subset h')), ih hl]
  | cons_cons a h ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    conv_rhs => rw [← ih hl]
    refine List.filter_congr fun x hx => ?_
    have hxa : x ≠ a := fun h' => ha (h' ▸ hx)
    simp [hxa]

/-- **There are letters whose twist moves act transitively to first order.** Let the letters `β i`
generate a dense subgroup of the compact group `K`, let `β (j i)` be the inverse of `β i`, and
suppose that no nonzero vector is fixed by all letters. Then there is a sequence `c` of letters of
the form `A ++ A`, where `A` is a word followed by its formal inverse, with these properties.

* Let `b` be the sequence `c`, written twice. The directions of the twist moves with `φ (p I)`,
  where `p I` is the product of the `b k` with `k ∈ I`, span the kernel of the derivative of the
  product of `b`.
* The derivatives of the products of `b` and of `c` are surjective. -/
theorem exists_letters [Finite ι] [CompactSpace K] (hρ : Continuous fun p : K × V => ρ p.1 p.2)
    (hiso : ∀ g x, ‖ρ g x‖ = ‖x‖) (hφ : Continuous φ) (hφρ : ∀ g p, φ (g * p * g⁻¹) = ρ g (φ p))
    (hspan : Submodule.span ℝ (range φ) = ⊤) {j : ι → ι} (hj : ∀ i, β (j i) = (β i)⁻¹)
    (hD : Dense (Subgroup.closure (range β) : Set K))
    (hfix : ∀ Y, (∀ i, ρ (β i) Y = Y) → Y = 0) :
    ∃ (B : List ι) (N : ℕ) (c : Fin N → ι), List.ofFn c = symmWord j B ++ symmWord j B ∧
      Submodule.span ℝ (range fun I : Finset (Fin (N + N)) =>
        twistVec ρ (· ∈ I) (fun k => β (Fin.append c c k))
          (φ (subProd (· ∈ I) fun k => β (Fin.append c c k)))) =
        LinearMap.ker (prodDeriv ρ fun k => β (Fin.append c c k)) ∧
      LinearMap.range (prodDeriv ρ fun k => β (Fin.append c c k)) = ⊤ ∧
      LinearMap.range (prodDeriv ρ fun k => β (c k)) = ⊤ := by
  classical
  obtain ⟨B, A, rfl, hA, hA₁, hA₂⟩ := exists_word hρ hiso hφ hspan hj hD
  set A := symmWord j B
  have hsurj : ∀ (N : ℕ) (b : Fin N → ι), (∀ i, ∃ k, b k = i) →
      LinearMap.range (prodDeriv ρ fun k => β (b k)) = ⊤ := fun N b hb =>
    range_prodDeriv ρ (innerₗ V) (fun g x y => inner_map_map_of_norm hiso g x y)
      nondegenerate_innerₗ _ fun Y hY => hfix Y fun i => by
        obtain ⟨k, rfl⟩ := hb i
        exact hY k
  have hget : ∀ i, ∃ k, (A ++ A).get k = i := fun i =>
    List.mem_iff_get.1 (List.mem_append_left A (hA i))
  refine ⟨B, (A ++ A).length, (A ++ A).get, List.ofFn_get _, ?_, hsurj _ _ fun i => ?_,
    hsurj _ _ hget⟩
  · set c := Fin.append (A ++ A).get (A ++ A).get with hc
    have h₁ : (List.finRange _).map c = A ++ A ++ (A ++ A) := by
      rw [← List.ofFn_eq_map, hc, List.ofFn_fin_append, List.ofFn_get]
    obtain ⟨P₁₂, P₃, h₂, h₃, h₄⟩ := List.map_eq_append_iff.1 h₁
    obtain ⟨P₁, P₂, rfl, h₅, h₆⟩ := List.map_eq_append_iff.1 h₃
    refine span_twistVec_eq_ker ρ (innerₗ V) (fun g x y => inner_map_map_of_norm hiso g x y)
      nondegenerate_innerₗ (fun k => β (c k)) (fun I : Finset _ => (· ∈ I)) _ (fun I => ?_)
      fun u hu => ?_
    · rw [← hφρ, mul_inv_cancel_right]
    · obtain ⟨Y, hY⟩ := exists_eq_sub_of_places (u := u) hiso hφρ hA hA₁ hA₂ h₅ h₆
        (h₄ ▸ List.sublist_append_left A A) fun w hw => by
          have h := hu w.toFinset
          rw [subProd_eq_prod, wordValue_eq_walk] at h
          simp only [List.mem_toFinset] at h
          rw [filter_mem_eq_of_sublist (h₂ ▸ hw) (List.nodup_finRange _)] at h
          exact h
      exact ⟨Y, fun k => hY k (h₂ ▸ List.mem_finRange k)⟩
  · obtain ⟨k, hk⟩ := hget i
    exact ⟨Fin.castAdd _ k, by rw [Fin.append_left, hk]⟩

end P0109.Twist
