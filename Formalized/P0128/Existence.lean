module

public import Formalized.P0128.Forms
import Mathlib.Data.Finsupp.Encodable

/-!
# P0128: every space with forms is a subspace of a space with (S)

Let `V` be a vector space with alternating forms `Bᵢ`, for `i ∈ I`, and let `X` be a basis of `V`.
The larger space has the basis of all pairs `(t, x)`, where `t` is a finite sequence of elements of
`I`, and `x` is an element of `X` or one additional point `*`. The values of the forms at the
elements of this basis are the following.

* `Bᵢ((it, x), (t, x)) = 1` and `Bᵢ((t, x), (it, x)) = -1`, where `it` is the sequence `t` with the
  new first element `i`.
* `Bᵢ((∅, x), (∅, y))` is the value `Bᵢ(x, y)` in `V`, for `x, y ∈ X`.
* All other values are `0`.

So `V` is a subspace. Let `aᵢ` be vectors that are not all zero. Take a pair `(t, x)` with a longest
possible sequence `t` such that the coefficient of `(t, x)` in one of these vectors, say in `aⱼ`, is
not zero. Then `∑ᵢ Bᵢ((jt, x), aᵢ)` is this coefficient. Hence the larger space satisfies (S).

If all forms on `V` are zero and `X` is countably infinite, then the larger space is the one in
Lemma 3.1 of the paper, for spaces without linear functionals. (There the words `u` are read from
the other side.) The paper needs only one space with (S).

* `P0128.Forms.exists_extension`: the result.
-/

@[expose] public section

namespace P0128

open Module

universe u

variable {K : Type*} [Field K] {I : Type*} {V : Type*} [AddCommGroup V] [Module K V] {X : Type*}

variable (K I X) in
/-- The space whose basis is the set of all pairs `(t, x)`, where `t` is a finite sequence of
elements of `I`, and `x` is an element of `X` or the additional point `none`. -/
abbrev SequenceSpace : Type _ := List I × Option X →₀ K

/-- The bilinear map with the value `1` at the pairs `((i :: t, x), (t, x))` of elements of the
basis and the value `0` at all other pairs. -/
noncomputable def shiftMap (i : I) :
    SequenceSpace K I X →ₗ[K] SequenceSpace K I X →ₗ[K] K :=
  Finsupp.bilinearCombination K K ∘ₗ LinearMap.funLeft K K (fun z => (i :: z.1, z.2)) ∘ₗ
    Finsupp.lcoeFun

/-- The projection onto `V` that maps `([], x)` to `x`, for `x` in the basis of `V`, and all other
elements of the basis to `0`. -/
noncomputable def rootMap (b : Basis X K V) : SequenceSpace K I X →ₗ[K] V :=
  Finsupp.linearCombination K fun z => match z with
    | ([], some x) => b x
    | _ => 0

/-- The embedding of `V` that maps an element `x` of the basis to `([], x)`. -/
noncomputable def rootEmbedding (b : Basis X K V) : V →ₗ[K] SequenceSpace K I X :=
  Finsupp.lmapDomain K K (fun x => ([], some x)) ∘ₗ b.repr.toLinearMap

/-- The forms on the larger space. -/
noncomputable def Forms.sequence (F : Forms K I V) (b : Basis X K V) :
    Forms K I (SequenceSpace K I X) where
  B i := shiftMap i - (shiftMap i).flip + (F.B i).compl₁₂ (rootMap b) (rootMap b)
  alt i x := by simp [F.alt]

theorem rootMap_rootEmbedding (b : Basis X K V) (v : V) :
    rootMap (I := I) b (rootEmbedding b v) = v := by
  rw [rootMap, rootEmbedding, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_mapDomain]
  exact b.linearCombination_repr v

theorem shiftMap_rootEmbedding (b : Basis X K V) (i : I) (v : V) (w : SequenceSpace K I X) :
    shiftMap i (rootEmbedding b v) w = 0 := by
  simp only [shiftMap, LinearMap.comp_apply, Finsupp.bilinearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.lcoeFun_apply, LinearMap.funLeft_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  have h : rootEmbedding b v (i :: z.1, z.2) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  exact (congrArg (w z • ·) h).trans (smul_zero _)

/-- The embedding of `V` preserves the forms. -/
theorem Forms.sequence_rootEmbedding (F : Forms K I V) (b : Basis X K V) (i : I) (v w : V) :
    (F.sequence b).B i (rootEmbedding b v) (rootEmbedding b w) = F.B i v w := by
  simp [Forms.sequence, shiftMap_rootEmbedding, rootMap_rootEmbedding]

/-- The values of the forms at an element `(j :: t, x)` of the basis. -/
theorem Forms.sequence_single [DecidableEq I] (F : Forms K I V) (b : Basis X K V) (i j : I)
    (t : List I) (x : Option X) (a : SequenceSpace K I X) :
    (F.sequence b).B i (Finsupp.single (j :: t, x) 1) a =
      (if i = j then a (t, x) else 0) - a (i :: j :: t, x) := by
  have h₁ : shiftMap i a (Finsupp.single (j :: t, x) 1) = a (i :: j :: t, x) := by
    simp [shiftMap, LinearMap.funLeft_apply]
  have h₂ : shiftMap i (Finsupp.single (j :: t, x) 1) a = if i = j then a (t, x) else 0 := by
    classical
    simp only [shiftMap, LinearMap.comp_apply, Finsupp.bilinearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.lcoeFun_apply]
    split_ifs with h
    · subst h
      rw [Finsupp.sum_eq_single (t, x)]
      · simp [LinearMap.funLeft_apply]
      · rintro ⟨s, y⟩ _ hs
        have : (i :: t, x) ≠ (i :: s, y) := fun h => hs (by simpa [eq_comm] using h)
        simp [LinearMap.funLeft_apply, this]
      · simp
    · refine Finset.sum_eq_zero fun s _ => ?_
      have : (j :: t, x) ≠ (i :: s.1, s.2) := fun h' => h (by simp_all)
      simp [LinearMap.funLeft_apply, this]
  have h₃ : rootMap b (Finsupp.single (j :: t, x) (1 : K)) = 0 := by
    simp [rootMap]
  simp only [Forms.sequence, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply, h₁, h₂,
    LinearMap.compl₁₂_apply, h₃, map_zero, LinearMap.zero_apply, add_zero]

/-- **The larger space satisfies (S).** -/
theorem Forms.separates_sequence [Fintype I] (F : Forms K I V) (b : Basis X K V) :
    (F.sequence b).Separates := by
  classical
  intro a ha
  -- a longest sequence that occurs in one of the vectors
  let S := Finset.univ.biUnion fun i => (a i).support
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    obtain ⟨z, hz⟩ := Finsupp.support_nonempty_iff.2 hi
    exact ⟨z, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hz⟩⟩
  obtain ⟨⟨t, x⟩, ht, hmax⟩ := S.exists_max_image (fun z => z.1.length) hS
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 ht
  refine ⟨Finsupp.single (j :: t, x) 1, ?_⟩
  have h0 : ∀ i, a i (i :: j :: t, x) = 0 := fun i => by
    by_contra hne
    have := hmax (i :: j :: t, x)
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.2 hne⟩)
    simp at this
  simpa [Forms.sequence_single, h0] using hj

/-- **Existence.** Every space `V` with alternating forms is a subspace of a space `W ≠ 0` with
alternating forms that satisfies (S). If `K` is finite and `V` is countable, then `W` can be chosen
countable. (The paper has the case of one space, Lemma 3.1.) -/
theorem Forms.exists_extension {K : Type} [Field K] {I : Type} [Fintype I] {V : Type u}
    [AddCommGroup V] [Module K V] (F : Forms K I V) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W) (H : Forms K I W) (f : V →ₗ[K] W),
      H.Separates ∧ Nontrivial W ∧ (Finite K → Countable V → Countable W) ∧
        Function.Injective f ∧ ∀ i x y, H.B i (f x) (f y) = F.B i x y := by
  let b := Basis.ofVectorSpace K V
  refine ⟨SequenceSpace K I (Basis.ofVectorSpaceIndex K V), inferInstance, inferInstance,
    F.sequence b, rootEmbedding b, F.separates_sequence b, inferInstance, fun _ _ => inferInstance,
    Function.LeftInverse.injective (g := rootMap b) (rootMap_rootEmbedding b),
    F.sequence_rootEmbedding b⟩

end P0128
