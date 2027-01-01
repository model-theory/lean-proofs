module

public import Formalized.P0049.Tree
import Formalized.Common.FiniteArrays
import Formalized.Common.NSOP1.Arrays
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.Supersimple
import Formalized.P0049.Box
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Pi

/-!
# Theories that are not simple

Let `T` be a theory that is not simple. So some formula `φ(x; y)` has the tree property for some
number `k`. We show that one of the following two statements holds.

1. Some formula has the tree property with pairwise inconsistent children.
2. Some formula has the tree property of the second kind.

If `T` has the property SOP₁, then the first statement holds. Otherwise `φ(x; y)` has the tree
property of the second kind, by the following argument. From a tree for `φ` we get rows of siblings:
the members of every row are children of the first member of the previous row, and by the pigeonhole
principle all members of a row have the same type over the previous rows, with respect to a given
finite set of formulas. The first members of the rows are consistent. By a criterion for SOP₁ it
follows that for every choice of one member in each of the rows many of the chosen members are
consistent. By the Ramsey theorem for products one finds large parts of the rows such that, for all
choices in these parts, the same rows have this property. These rows form an array for the tree
property of the second kind.

* `FirstOrder.Language.Theory.exists_hasTwoTreePropertyIn_or_hasTreePropertyTwo`: the theorem.
-/

public section

universe u v w u₁ u₂

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- A formula with the property SOP₁ has the tree property with pairwise inconsistent children. -/
theorem Formula.HasSOPOneIn.hasTwoTreePropertyIn {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] (h : φ.HasSOPOneIn M) :
    φ.HasTwoTreePropertyIn M := by
  obtain ⟨b, hpath, hsplit⟩ := h
  -- the sequence `i₁, …, iₙ` of numbers becomes the sequence `0^i₁ 1 … 0^iₙ 1`
  let f : List ℕ → List Bool := fun s => s.flatMap fun i => List.replicate i false ++ [true]
  have hf (s t : List ℕ) : f (s ++ t) = f s ++ f t := List.flatMap_append
  have hf' (s : List ℕ) (i : ℕ) : f (s ++ [i]) = f s ++ List.replicate i false ++ [true] := by
    rw [hf, List.append_assoc]
    exact congrArg _ (List.append_nil _)
  have key {s : List ℕ} {i j : ℕ} (hij : i < j) :
      f s ++ List.replicate i false ++ [false] <+: f (s ++ [j]) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine ⟨List.replicate k false ++ [true], ?_⟩
    rw [hf', show i + k + 1 = i + (1 + k) by omega, List.replicate_add, List.replicate_add]
    simp
  refine ⟨fun s => b (f s), fun s i j hij ⟨a, hi, hj⟩ => ?_, fun s => ?_⟩
  · rcases hij.lt_or_gt with h | h
    · exact hsplit _ _ (key h) ⟨a, hj, hf' s i ▸ hi⟩
    · exact hsplit _ _ (key h) ⟨a, hi, hf' s j ▸ hj⟩
  · obtain ⟨a, ha⟩ := hpath (f s)
    refine ⟨a, fun t ⟨r, hr⟩ _ => ha _ ⟨f r, ?_⟩⟩
    rw [← hf, hr]

/-- Infinitely many members of a sequence of tuples satisfy the same formulas from a finite set over
a finite set of parameters. -/
private theorem exists_injective_agreeOn {𝕄 : Type w} [L.Structure 𝕄] {m : ℕ}
    (Δ : Finset (Σ s : ℕ, L.Formula (Fin m ⊕ Fin s))) {U : Set 𝕄} (hU : U.Finite)
    (r : ℕ → Fin m → 𝕄) : ∃ g : ℕ → ℕ, Function.Injective g ∧
      ∀ i j, AgreeOn Δ U (r (g i)) (r (g j)) := by
  have := hU.to_subtype
  let code (j : ℕ) (x : Σ ψ : Δ, (Fin ψ.1.1 → U)) : Prop :=
    x.1.1.2.Realize (Sum.elim (r j) fun i => x.2 i)
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber code
  let g : ℕ ↪ code ⁻¹' {c} := Infinite.natEmbedding _
  refine ⟨fun i => g i, Subtype.val_injective.comp g.injective, fun i j ψ hψ e he => ?_⟩
  have h : code (g i) = code (g j) := (g i).2.trans (g j).2.symm
  exact iff_of_eq (congr_fun h ⟨⟨ψ, hψ⟩, fun i => ⟨e i, he i⟩⟩)

namespace Theory

/-- **Theories that are not simple** have a formula with the tree property whose children are
pairwise inconsistent, or a formula with the tree property of the second kind. -/
theorem exists_hasTwoTreePropertyIn_or_hasTreePropertyTwo {T : L.Theory} (h : ¬ T.IsSimple) :
    (∃ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type (max u v)) (_ : L.Structure M)
      (_ : Nonempty M) (_ : M ⊨ T), φ.HasTwoTreePropertyIn M) ∨
    ∃ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.HasTreePropertyTwo φ := by
  classical
  by_cases hN : T.IsNSOP1
  swap
  · simp only [IsNSOP1, not_forall, not_not] at hN
    obtain ⟨m, n, φ, M, _, _, _, hφ⟩ := hN
    exact .inl ⟨m, n, φ, M, inferInstance, inferInstance, inferInstance, hφ.hasTwoTreePropertyIn⟩
  right
  simp only [IsSimple, not_forall, not_not] at h
  obtain ⟨m, n, φ, M, _, _, _, k, b₀, hk₀, hb₀⟩ := h
  obtain ⟨𝕄, _, f, κ, _, _, -, -⟩ :=
    exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0} (L := L) M ∅ (Fin 0)
  have : Nonempty 𝕄 := .map f inferInstance
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have : IsNSOP1In L 𝕄 := hN.isNSOP1In
  -- the tree in the monster model
  let b (s : List ℕ) : Fin n → 𝕄 := f ∘ b₀ s
  have hk (s : List ℕ) (I : Finset ℕ) (hI : I.card = k) :
      ¬ ∃ a : Fin m → 𝕄, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i]))) := fun ⟨a, ha⟩ =>
    hk₀ s I hI (f.exists_forall_realize (φ := fun _ => φ) (b := fun i => b₀ (s ++ [i])) ha)
  have hb (s : List ℕ) : ∃ a : Fin m → 𝕄, ∀ t, t <+: s → t ≠ [] →
      φ.Realize (Sum.elim a (b t)) := by
    obtain ⟨a, ha⟩ := hb₀ s
    refine ⟨f ∘ a, fun t ht hne => ?_⟩
    rw [← Sum.comp_elim, f.map_formula]
    exact ha t ht hne
  refine ⟨m, n, φ, hasTreePropertyTwo_of_forall_exists_isArray (k := k) fun q =>
    ⟨𝕄, inferInstance, inferInstance, inferInstance, ?_⟩⟩
  -- it is enough to find an array of size `q + 1`
  suffices ∃ B : Fin (q + 1) → Fin (q + 1) → Fin n → 𝕄, φ.IsArray k B by
    obtain ⟨B, hB⟩ := this
    exact ⟨_, hB.comp Fin.castSuccEmb Fin.castSuccEmb⟩
  obtain ⟨N, Δ, hΔ⟩ := exists_not_kArray_of_agreeOn (𝕄 := 𝕄) φ (q + 1)
  obtain ⟨J, hJ⟩ := P0049.exists_box (Fin (q + 1) → Fin N) (q + 1) N
  -- the children of a node that have the same type over a finite set
  choose col hcol hagree using fun (s : List ℕ) (U : {U : Set 𝕄 // U.Finite}) =>
    exists_injective_agreeOn Δ U.2 fun i => b (s ++ [i])
  -- the sequence of the rows: a node, and the set of all elements that were used before
  let St := List ℕ × {U : Set 𝕄 // U.Finite}
  let next (S : St) : St := (S.1 ++ [col S.1 S.2 0],
    ⟨S.2.1 ∪ ⋃ j ∈ Finset.range (J + 1), range (b (S.1 ++ [col S.1 S.2 j])),
      S.2.2.union ((Finset.finite_toSet _).biUnion fun _ _ => finite_range _)⟩)
  let st : ℕ → St := Nat.rec ([], ⟨∅, finite_empty⟩) fun _ S => next S
  have hst (i : ℕ) : st (i + 1) = next (st i) := rfl
  let e (i j : ℕ) : Fin n → 𝕄 := b ((st i).1 ++ [col (st i).1 (st i).2 j])
  have hprefix : ∀ i j, i ≤ j → (st i).1 <+: (st j).1 := by
    intro i j hij
    induction hij with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (List.prefix_append _ _)
  have hmono : ∀ i j, i ≤ j → (st i).2.1 ⊆ (st j).2.1 := by
    intro i j hij
    induction hij with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans subset_union_left
  have hused (i j : ℕ) (hj : j < J + 1) (i' : ℕ) (hi' : i < i') : range (e i j) ⊆ (st i').2.1 :=
    (Subset.trans (subset_biUnion_of_mem (u := fun j => range (e i j))
      (Finset.mem_coe.2 (Finset.mem_range.2 hj))) subset_union_right).trans (hmono (i + 1) i' hi')
  have hpath : ∃ a : Fin m → 𝕄, ∀ i < N, φ.Realize (Sum.elim a (e i 0)) := by
    obtain ⟨a, ha⟩ := hb (st N).1
    exact ⟨a, fun i hi => ha (st (i + 1)).1 (hprefix _ _ hi) (by simp [hst, next])⟩
  -- for every choice of one member in each row, many of the chosen members are consistent
  have key (g : Fin N → Fin J) : ∃ c : Fin (q + 1) → Fin N, Function.Injective c ∧
      ∃ a : Fin m → 𝕄, ∀ i, φ.Realize (Sum.elim a (e (c i) (g (c i) + 1))) := by
    let d (i : ℕ) : Fin n → 𝕄 := if h : i < N then e i (g ⟨i, h⟩ + 1) else e i 0
    have hagr : ∀ i < N, AgreeOn Δ (entries (fun i => e i 0) (Iio i) ∪ entries d (Iio i))
        (e i 0) (d i) := by
      intro i hi
      have hsub : entries (fun i => e i 0) (Iio i) ∪ entries d (Iio i) ⊆ (st i).2.1 := by
        rintro x (⟨i', hi', l, rfl⟩ | ⟨i', hi', l, rfl⟩)
        · exact hused i' 0 (Nat.succ_pos _) i hi' (mem_range_self l)
        · have hi'N : i' < N := lt_trans hi' hi
          simp only [d, hi'N, dite_true]
          exact hused i' _ (Nat.succ_lt_succ (g ⟨i', hi'N⟩).2) i hi' (mem_range_self l)
      have : d i = e i (g ⟨i, hi⟩ + 1) := by simp only [d, hi, dite_true]
      rw [this]
      exact (hagree (st i).1 (st i).2 0 _).mono Subset.rfl hsub
    obtain ⟨c, hcN, hcanti, a, ha⟩ := hΔ (fun i => e i 0) d hagr hpath
    refine ⟨fun i => ⟨c i, hcN i i.2⟩, fun i j hij => ?_, a, fun i => ?_⟩
    · have hij' : c i = c j := congrArg Fin.val hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact (hcanti i j h j.2).ne hij'.symm
      · exact (hcanti j i h i.2).ne hij'
    · have := ha i i.2
      simpa only [d, hcN i i.2, dite_true] using this
  choose χ hχ hχ' using key
  -- a box on which the same rows are selected
  obtain ⟨r, γ, hr, hγ⟩ := hJ χ
  have hγinj : Function.Injective γ := hγ (fun _ => 0) ▸ hχ _
  refine ⟨fun i j => e (γ i) (r (γ i) j + 1), fun i s hs ⟨a, ha⟩ => ?_, fun h => ?_⟩
  · refine hk (st (γ i)).1 (s.image fun j => col (st (γ i)).1 (st (γ i)).2 (r (γ i) j + 1)) ?_
      ⟨a, fun l hl => ?_⟩
    · rw [Finset.card_image_of_injective _ fun j j' hjj' => hr (γ i) (Fin.val_injective
        (Nat.succ_injective (hcol _ _ hjj'))), hs]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
      exact ha j hj
  · let h' (l : Fin N) : Fin (q + 1) := if hl : ∃ i, γ i = l then h hl.choose else 0
    have hh' (i : Fin (q + 1)) : h' (γ i) = h i := by
      have hl : ∃ i', γ i' = γ i := ⟨i, rfl⟩
      simp only [h', hl, dite_true]
      rw [hγinj hl.choose_spec]
    obtain ⟨a, ha⟩ := hχ' fun l => r l (h' l)
    rw [hγ h'] at ha
    exact ⟨a, fun i => by simpa only [hh'] using ha i⟩

end Theory

end FirstOrder.Language
