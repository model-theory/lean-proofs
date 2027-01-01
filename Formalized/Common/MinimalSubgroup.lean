module

public import Formalized.Common.InterpGroupOver
public import Mathlib.GroupTheory.Index
import Formalized.Common.EncardUnion
import Formalized.Common.SortOverMap

/-!
# Strongly minimal subgroups of finite index

Let `G` be an infinite group that is interpretable in a structure `U`. Suppose that

* there is a number `l` such that `G` does not contain `l + 1` pairwise disjoint infinite definable
  subsets, and
* in every definable family of subsets of `G` the finite members have a bounded number of elements.

Then `G` has a definable subgroup of finite index that is strongly minimal
(`InterpGroup.exists_isStronglyMinimal_subgroup`). It is the smallest definable subgroup of finite
index. For groups of Morley rank 1 this is a well-known fact, see B. Poizat, *Stable groups*,
Mathematical Surveys and Monographs 87, American Mathematical Society, 2001. Here is the proof; it
counts elements instead of using ranks. An infinite definable set is called *minimal* if each of its
definable subsets is finite or has a finite complement in it.

* By the first hypothesis `G` is a finite union of minimal sets. Let `X` be one of them, and let `H`
  be the set of the elements `h` such that `h X` is equal to `X` up to finitely many elements. This
  is a subgroup, and it is definable by the second hypothesis.
* For every `g` the set `g X` contains almost all elements of one of the minimal sets. If it is the
  same one for `g` and `g'`, then `g` and `g'` belong to the same coset of `H`. So the index of `H`
  is finite, and there is a coset `H b` that contains almost all elements of `X`.
* The set `H b` has only finitely many elements outside of `X`. For suppose that there are
  infinitely many. Then for every `x` in `X` that belongs to `H b` there are infinitely many `h` in
  `H` with `h x ∉ X`, and these `h` contain almost all elements of one of the minimal sets. It is
  the same one for infinitely many `x`. So for every number `k` there is `h` in `H` that maps more
  than `k` elements of `X` to elements outside of `X`. This contradicts the second hypothesis.
* So `H b` is minimal, and hence `H` is minimal.

The two hypotheses follow if there are finite-to-one correspondences between `G` and a strongly
minimal sort, indexed by an infinite set, such that every element of `G` occurs in all of them with
a bounded number of exceptions (`InterpGroup.exists_bounds_of_correspondence`). This is useful for a
group `G` that acts on a strongly minimal sort such that an element of `G` is determined by the
image of one point up to finitely many possibilities.
-/

@[expose] public section

open Set

universe u v w w'

namespace FirstOrder.Language

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {A : Set U} {Y : Type*}

/-- Let `X` be an infinite subset of a group such that for every `h` the set of all `x ∈ X` with
`h * x ∈ X` is finite or contains almost all elements of `X`. Then the elements `h` for which this
set is infinite form a subgroup. -/
theorem _root_.Subgroup.exists_of_minimal {G : Type*} [Group G] {X : Set G} (hX : X.Infinite)
    (hmin : ∀ h, {x | x ∈ X ∧ h * x ∈ X}.Infinite → (X \ {x | x ∈ X ∧ h * x ∈ X}).Finite) :
    ∃ H : Subgroup G, ∀ h, h ∈ H ↔ {x | x ∈ X ∧ h * x ∈ X}.Infinite := by
  let F : G → Set G := fun h => {x | x ∈ X ∧ h * x ∈ X}
  have hinv : ∀ h, (F h).Infinite → (F h⁻¹).Infinite := fun h hh =>
    (hh.image (mul_right_injective h).injOn).mono (by
      rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨hx', by simpa using hx⟩)
  refine ⟨{
    carrier := {h | (F h).Infinite}
    one_mem' := hX.mono fun x hx => ⟨hx, by simpa using hx⟩
    mul_mem' := fun {a b} ha hb => ?_
    inv_mem' := fun {h} hh => hinv h hh }, fun h => Iff.rfl⟩
  have h₁ : (F b⁻¹ ∩ F a).Infinite := fun h₁ => hX <|
    (((hmin _ (hinv b hb)).union (hmin a ha)).union h₁).subset fun x hx => by
      by_cases h₂ : x ∈ F b⁻¹ <;> by_cases h₃ : x ∈ F a <;> simp_all [F]
  refine (h₁.image (mul_right_injective b⁻¹).injOn).mono ?_
  rintro _ ⟨x, ⟨⟨-, hx⟩, -, hx'⟩, rfl⟩
  exact ⟨hx, by simpa [mul_assoc] using hx'⟩

namespace InterpGroup

variable {G : Type w'} [Group G] (D : L.InterpGroup U G)

/-- Let `G` be an infinite interpretable group. If there is a bound for the number of pairwise
disjoint infinite definable subsets, and if in every definable family of subsets the finite members
have a bounded number of elements, then `G` has an infinite definable subgroup `H` of finite index
such that every definable subset of `H` is finite or has a finite complement in `H`. -/
theorem exists_minimal_subgroup [Infinite G] (l : ℕ)
    (h₁ : ¬ ∃ E : Fin (l + 1) → Set G, (∀ i, D.IsDefinable (E i)) ∧ (∀ i, (E i).Infinite) ∧
      Pairwise fun i j => Disjoint (E i) (E j))
    (h₂ : ∀ (m : ℕ) (S : Set (Fin D.n ⊕ Fin m → U)), (univ : Set U).Definable L S →
      ∃ k : ℕ, ∀ c : Fin m → U, (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).Infinite ∨
        (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).encard ≤ k) :
    ∃ H : Subgroup G, D.IsDefinable (H : Set G) ∧ H.FiniteIndex ∧ (H : Set G).Infinite ∧
      ∀ S ⊆ (H : Set G), D.IsDefinable S → S.Finite ∨ ((H : Set G) \ S).Finite := by
  have hD := D.isOver_univ
  let π := D.toSort hD
  let _ := π.plotSpace
  have hm : L.DefinableOver (univ : Set U) fun p : G × G => p.1 * p.2 := hD.definableOver_mul
  simp only [isDefinable_iff hD] at h₁ ⊢
  -- the finite members of a definable family have a bounded number of elements
  have hb : ∀ S : G → Set G, L.DefinableOver (univ : Set U) S →
      ∃ k : ℕ, ∀ g, (S g).Infinite ∨ (S g).encard ≤ k := by
    intro S hS
    obtain ⟨S', hS', h⟩ := D.exists_definable_family hD
      (S := fun c => S (π.proj c)) (hS.comp (π.definableOver_proj subset_rfl))
    obtain ⟨k, hk⟩ := h₂ _ S' hS'
    refine ⟨k, fun g => ?_⟩
    obtain ⟨c, rfl⟩ := π.surjective g
    rw [← h c]
    exact hk c
  -- a partition of `G` into minimal sets
  obtain ⟨r, E, -, hE, -, hE'⟩ := exists_minimal_partition (L := L) (M := U) (Z := (univ : Set G))
    (DefinableOver.const_prop True) Set.infinite_univ (l := l) (by
      rintro ⟨E, hE, hd⟩
      exact h₁ ⟨E, fun i => (hE i).1, fun i => (hE i).2.2, hd⟩)
  have hpiece : ∀ S : Set G, L.IsDefinableSetOver (univ : Set U) S → S.Infinite →
      ∃ i, (E i \ S).Finite := by
    intro S hS hinf
    by_contra! h
    refine hinf ?_
    have h₁ : S = ⋃ i, S ∩ E i := by rw [← inter_iUnion, hE, inter_univ]
    rw [h₁]
    refine Set.finite_iUnion fun i => ((hE' i).2.2 _ inter_subset_right ?_).resolve_right ?_
    · exact DefinableOver.and hS (hE' i).1
    · rw [sdiff_inter_self_eq_sdiff]
      exact h i
  obtain ⟨i₀, -⟩ := hpiece univ (DefinableOver.const_prop True) Set.infinite_univ
  -- a minimal set `X`, and its stabilizer `H` modulo finite sets
  obtain ⟨hX, hXinf, hXmin⟩ := hE' i₀
  set X := E i₀
  let F : G → Set G := fun h => {x | x ∈ X ∧ h * x ∈ X}
  have hF : L.DefinableOver (univ : Set U) F := by
    refine DefinableOver.ofPred ?_
    fun_prop (disch := assumption)
  have hFX : ∀ h, (F h).Infinite → (X \ F h).Finite := fun h hh =>
    (hXmin (F h) (fun x hx => hx.1)
      (hF.isDefinableSetOver (π.definableOver_const h))).resolve_left hh
  obtain ⟨H, hH⟩ : ∃ H : Subgroup G, ∀ h, h ∈ H ↔ (F h).Infinite :=
    Subgroup.exists_of_minimal hXinf hFX
  have hHdef : L.DefinableOver (univ : Set U) fun h => h ∈ H := by
    obtain ⟨k, hk⟩ := hb F hF
    refine (congrArg (L.DefinableOver (univ : Set U)) ?_).mp
      (π.definableOver_encard_le subset_rfl (P := fun h x => x ∈ F h)
        (DefinableOver.set_iff.1 hF) k).not
    ext h
    rw [hH]
    exact ⟨fun h' => (hk h).resolve_right h', fun h' h'' => h' (finite_of_encard_le_coe h'')⟩
  -- the index of `H` is at most the number of the minimal sets
  have hgX : ∀ g, ∃ i, (E i \ {y | g⁻¹ * y ∈ X}).Finite := fun g => by
    refine hpiece _ ?_ ((hXinf.image (mul_right_injective g).injOn).mono ?_)
    · have hg := π.definableOver_const (X := G) g⁻¹
      change L.DefinableOver (univ : Set U) fun y => g⁻¹ * y ∈ X
      fun_prop (disch := assumption)
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hx
  choose j hj using hgX
  have hjH : ∀ g g', j g = j g' → g⁻¹ * g' ∈ H := fun g g' h => by
    have h₁ : ({y | g⁻¹ * y ∈ X} ∩ {y | g'⁻¹ * y ∈ X}).Infinite := fun h₁ => (hE' (j g)).2.1 <|
      (((hj g).union (h ▸ hj g')).union h₁).subset fun x hx => by
        by_cases h₂ : g⁻¹ * x ∈ X <;> by_cases h₃ : g'⁻¹ * x ∈ X <;> simp [hx, h₂, h₃]
    refine (hH _).2 ((h₁.image (mul_right_injective g'⁻¹).injOn).mono ?_)
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx', by simpa [mul_assoc] using hx⟩
  have hfin : Finite (G ⧸ H) := Finite.of_injective (fun q : G ⧸ H => j q.out) fun q q' h => by
    rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 (hjH _ _ h)
  -- a coset of `H` that contains almost all elements of `X`
  obtain ⟨a, ha⟩ : ∃ a, {x | x ∈ X ∧ x * a ∈ H}.Infinite := by
    by_contra! h
    refine hXinf ((Set.finite_iUnion fun q : G ⧸ H => h q.out).subset fun x hx => ?_)
    refine mem_iUnion.2 ⟨((x⁻¹ : G) : G ⧸ H), hx, ?_⟩
    simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((x⁻¹ : G) : G ⧸ H)).symm
  have hadef : ∀ S : Set G, L.IsDefinableSetOver (univ : Set U) S →
      L.DefinableOver (univ : Set U) fun x => x * a ∈ S := fun S hS => by
    have ha := π.definableOver_const (X := G) a
    fun_prop (disch := assumption)
  -- the main step: the coset has only finitely many elements outside of `X`
  have hW : {w | w * a ∈ H ∧ w ∉ X}.Finite := by
    by_contra hW
    have hWdef : L.DefinableOver (univ : Set U) fun w => w * a ∈ H ∧ w ∉ X :=
      (hadef _ hHdef).and (DefinableOver.not hX)
    -- for `x` in the coset, almost all elements of some `E i` map `x` to a point outside of `X`
    let T : G → Set G := fun x => {h | h ∈ H ∧ h * x * a ∈ H ∧ h * x ∉ X}
    have hT : ∀ x, x * a ∈ H → ∃ i, (E i \ T x).Finite := fun x hx => by
      refine hpiece _ ?_ ((Set.Infinite.image (mul_left_injective x⁻¹).injOn hW).mono ?_)
      · exact DefinableOver.and hHdef (hWdef.comp (g := fun h => h * x)
          (hm.comp (DefinableOver.id.prodMk (π.definableOver_const x))))
      · rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
        refine ⟨?_, by simpa using hw, by simpa using hw'⟩
        simpa [mul_assoc] using H.mul_mem hw (H.inv_mem hx)
    -- the same `i` occurs for infinitely many elements `x` of `X`
    obtain ⟨i, hi⟩ : ∃ i, {x | (x ∈ X ∧ x * a ∈ H) ∧ (E i \ T x).Finite}.Infinite := by
      by_contra! h
      refine ha ((Set.finite_iUnion h).subset fun x hx => ?_)
      obtain ⟨i, hi⟩ := hT x hx.2
      exact mem_iUnion.2 ⟨i, hx, hi⟩
    obtain ⟨k, hk⟩ := hb (fun h => {x | x ∈ X ∧ h * x ∉ X}) (by
      refine DefinableOver.ofPred ?_
      fun_prop (disch := assumption))
    obtain ⟨Q, hQ, hQk⟩ := Set.exists_subset_encard_eq (s := {x | (x ∈ X ∧ x * a ∈ H) ∧
      (E i \ T x).Finite}) (k := ((k + 1 : ℕ) : ℕ∞))
      (by rw [Set.Infinite.encard_eq hi]; exact le_top)
    have hQfin : Q.Finite := Set.finite_of_encard_eq_coe hQk
    -- so there is an element that maps more than `k` elements of `X` to points outside of `X`
    obtain ⟨h, hh, hh'⟩ := ((hE' i).2.1.sdiff (hQfin.biUnion fun x hx => (hQ hx).2)).nonempty
    have hhT : ∀ x ∈ Q, h ∈ T x := fun x hx => by
      by_contra h'
      exact hh' (mem_iUnion₂.2 ⟨x, hx, hh, h'⟩)
    obtain ⟨x₀, hx₀⟩ : Q.Nonempty := by
      rw [← Set.encard_pos, hQk]
      exact_mod_cast Nat.succ_pos k
    have h₁ : {x | x ∈ X ∧ h * x ∉ X}.Finite :=
      (hFX h ((hH h).1 (hhT x₀ hx₀).1)).subset fun x hx => ⟨hx.1, fun h' => hx.2 h'.2⟩
    have h₂ := (Set.encard_le_encard (t := {x | x ∈ X ∧ h * x ∉ X}) fun x hx =>
      ⟨(hQ hx).1.1, (hhT x hx).2.2⟩).trans ((hk h).resolve_left fun h' => h' h₁)
    rw [hQk] at h₂
    exact absurd h₂ (by exact_mod_cast Nat.not_succ_le_self k)
  refine ⟨H, hHdef, Subgroup.finiteIndex_of_finite_quotient, ?_, fun S hSH hS => ?_⟩
  · refine (ha.image (mul_left_injective a).injOn).mono ?_
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    exact hx
  · -- a definable subset of `H` corresponds to a definable subset of `X`, up to finite sets
    have key : ∀ S' ⊆ (H : Set G), {x | x ∈ X ∧ x * a ∈ S'}.Finite → S'.Finite := by
      intro S' hS' h
      refine ((h.union hW).image (· * a)).subset fun y hy => ⟨y * a⁻¹, ?_, by simp⟩
      by_cases h' : y * a⁻¹ ∈ X
      · exact .inl ⟨h', by simpa using hy⟩
      · exact .inr ⟨by simpa using hS' hy, h'⟩
    refine (hXmin {x | x ∈ X ∧ x * a ∈ S} (fun x hx => hx.1)
      (DefinableOver.and hX (hadef S hS))).imp (key S hSH) fun h => ?_
    refine key _ sdiff_subset (h.subset fun x hx => ⟨hx.1, fun h' => hx.2.2 h'.2⟩)

/-- Let `G` be an infinite interpretable group. If there is a bound for the number of pairwise
disjoint infinite definable subsets, and if in every definable family of subsets the finite members
have a bounded number of elements, then `G` has a strongly minimal definable subgroup of finite
index. -/
theorem exists_isStronglyMinimal_subgroup [Infinite G] (l : ℕ)
    (h₁ : ¬ ∃ E : Fin (l + 1) → Set G, (∀ i, D.IsDefinable (E i)) ∧ (∀ i, (E i).Infinite) ∧
      Pairwise fun i j => Disjoint (E i) (E j))
    (h₂ : ∀ (m : ℕ) (S : Set (Fin D.n ⊕ Fin m → U)), (univ : Set U).Definable L S →
      ∃ k : ℕ, ∀ c : Fin m → U, (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).Infinite ∨
        (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).encard ≤ k) :
    ∃ (H : Subgroup G) (hH : D.IsDefinable (H : Set G)),
      H.FiniteIndex ∧ (D.subgroup H hH).IsStronglyMinimal := by
  obtain ⟨H, hH, hHfin, hHinf, hHmin⟩ := D.exists_minimal_subgroup l h₁ h₂
  refine ⟨H, hH, hHfin, hHinf.to_subtype, fun m S hS => ?_⟩
  have hD := D.isOver_univ
  let π := D.toSort hD
  let _ := π.plotSpace
  -- the given family as a family of subsets of `G`
  let S₁ : (Fin m → U) → Set G := fun c =>
    {g | g ∈ H ∧ ∃ x : Fin D.n → U, (x ∈ D.carrier ∧ Sum.elim x c ∈ S) ∧ g = π.proj x}
  have hS₁ : L.DefinableOver (univ : Set U) S₁ := by
    have hH' : L.IsDefinableSetOver (univ : Set U) (H : Set G) := (isDefinable_iff hD).1 hH
    have hS' : L.IsDefinableSetOver (univ : Set U) S := isDefinableSetOver_iff_definable.2 hS
    have hc : L.IsDefinableSetOver (univ : Set U) D.carrier := hD.definableOver_mem
    refine DefinableOver.ofPred (DefinableOver.and (hH'.comp DefinableOver.snd)
      (DefinableOver.exists_tuple (DefinableOver.and ?_ (π.definableOver_eq ?_ ?_))))
    · fun_prop (disch := assumption)
    · fun_prop
    · exact (π.definableOver_proj subset_rfl).comp DefinableOver.snd
  have hS₂ : L.DefinableOver (univ : Set U) fun c => (H : Set G) \ S₁ c :=
    DefinableOver.ofPred ((DefinableOver.comp ((isDefinable_iff hD).1 hH) DefinableOver.snd).and
      (DefinableOver.set_iff.1 hS₁).not)
  have himage : ∀ c, S₁ c = Subtype.val '' ((D.subgroup H hH).proj ''
      {x | x ∈ (D.subgroup H hH).carrier ∧ Sum.elim x c ∈ S}) := by
    intro c
    ext g
    constructor
    · rintro ⟨hg, x, ⟨hx, hxS⟩, rfl⟩
      have hx' : D.proj x ∈ H := by rwa [← toSort_proj hD hx]
      exact ⟨_, ⟨x, ⟨⟨hx, hx'⟩, hxS⟩, rfl⟩,
        (coe_proj_subgroup hH hx').trans (toSort_proj hD hx).symm⟩
    · rintro ⟨_, ⟨x, ⟨⟨hx, hx'⟩, hxS⟩, rfl⟩, rfl⟩
      rw [coe_proj_subgroup hH hx']
      exact ⟨hx', x, ⟨hx, hxS⟩, (toSort_proj hD hx).symm⟩
  obtain ⟨S₁', hS₁', h₃⟩ := D.exists_definable_family hD hS₁
  obtain ⟨S₂', hS₂', h₄⟩ := D.exists_definable_family hD hS₂
  obtain ⟨k₁, hk₁⟩ := h₂ m S₁' hS₁'
  obtain ⟨k₂, hk₂⟩ := h₂ m S₂' hS₂'
  refine ⟨max k₁ k₂, fun c => ?_⟩
  have h₅ := hk₁ c
  have h₆ := hk₂ c
  rw [h₃ c] at h₅
  rw [h₄ c] at h₆
  rcases hHmin (S₁ c) (fun g hg => hg.1) ((isDefinable_iff hD).2
    (hS₁.isDefinableSetOver (DefinableOver.const_tuple fun i =>
      (L.dcl U).le_closure _ (mem_univ (c i))))) with h | h
  · refine .inl ?_
    rw [← Subtype.val_injective.encard_image, ← himage c]
    exact (h₅.resolve_left fun h' => h' h).trans (by exact_mod_cast le_max_left k₁ k₂)
  · refine .inr ?_
    rw [← Subtype.val_injective.encard_image,
      image_compl_eq_range_sdiff_image Subtype.val_injective, ← himage c, Subtype.range_coe]
    exact (h₆.resolve_left fun h' => h' h).trans (by exact_mod_cast le_max_right k₁ k₂)

omit [Group G] in
/-- Let `(R i)` be relations between `G` and `Y` such that for every `g` there are at most `k₀`
indices `i` for which no `y` is related to `g` by `R i`. If `J` is a set of more than `k₀` indices,
then every subset `S` of `G` is covered by the sets of the elements that are related to `y` by
`R i`, where `i` belongs to `J` and `y` is related to an element of `S`. -/
theorem subset_iUnion_of_correspondence {I : Type*} {R : I → G → Y → Prop} {k₀ : ℕ}
    (h₀ : ∀ g, {i | ¬ ∃ y, R i g y}.encard ≤ k₀) {J : Set I} (hJ : J.encard = (k₀ + 1 : ℕ))
    (S : Set G) : S ⊆ ⋃ i ∈ J, ⋃ y ∈ {y | ∃ g ∈ S, R i g y}, {g | R i g y} := fun g hg => by
  obtain ⟨i, hi, y, hy⟩ : ∃ i ∈ J, ∃ y, R i g y := by
    by_contra! h
    have := (Set.encard_le_encard (t := {i | ¬ ∃ y, R i g y}) fun i hi => by
      simpa using h i hi).trans (h₀ g)
    rw [hJ] at this
    exact absurd this (by exact_mod_cast Nat.not_succ_le_self k₀)
  exact mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨y, ⟨g, hg, hy⟩, hy⟩⟩

/-- Let `(R i)`, `i : I`, be infinitely many definable relations between an interpretable group `G`
and a strongly minimal sort `Y`. Suppose that for every `g : G` there are at most `k₀` indices `i`
such that no `y` is related to `g` by `R i`, and that `R i` relates every `g` to at most `m₁`
elements `y` and every `y` to at most `m₂` elements `g`. Then `G` does not contain `m₂ + 1` pairwise
disjoint infinite definable subsets, and in every definable family of subsets of `G` the finite
members have a bounded number of elements. -/
theorem exists_bounds_of_correspondence {π : SortOver L A Y} (hπ : π.IsStronglyMinimal)
    {I : Type*} [Infinite I] (R : I → G → Y → Prop)
    (hR : ∀ i, letI := π.plotSpace
      L.DefinableOver (univ : Set U) fun p : (Fin D.n → U) × Y =>
        p.1 ∈ D.carrier ∧ R i (D.proj p.1) p.2)
    {k₀ m₁ m₂ : ℕ} (h₀ : ∀ g, {i | ¬ ∃ y, R i g y}.encard ≤ k₀)
    (h₁ : ∀ i g, {y | R i g y}.encard ≤ m₁) (h₂ : ∀ i y, {g | R i g y}.encard ≤ m₂) :
    (¬ ∃ E : Fin (m₂ + 1) → Set G, (∀ i, D.IsDefinable (E i)) ∧ (∀ i, (E i).Infinite) ∧
      Pairwise fun i j => Disjoint (E i) (E j)) ∧
    ∀ (m : ℕ) (S : Set (Fin D.n ⊕ Fin m → U)), (univ : Set U).Definable L S →
      ∃ k : ℕ, ∀ c : Fin m → U, (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).Infinite ∨
        (D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}).encard ≤ k := by
  let _ := π.plotSpace
  have _ : Infinite Y := hπ.1
  constructor
  · rintro ⟨E, hE, hinf, hd⟩
    -- for almost all `i`, infinitely many elements `y` are related to an element of `E j`
    have h₃ : ∀ j, {i | {y | ∃ g ∈ E j, R i g y}.Finite}.Finite := fun j => by
      by_contra h
      obtain ⟨J, hJ, hJk⟩ := Set.exists_subset_encard_eq (k := ((k₀ + 1 : ℕ) : ℕ∞))
        (by rw [Set.Infinite.encard_eq h]; exact le_top)
      refine hinf j (((Set.finite_of_encard_eq_coe hJk).biUnion fun i hi =>
        (hJ hi).biUnion fun y _ => ?_).subset (subset_iUnion_of_correspondence h₀ hJk (E j)))
      exact finite_of_encard_le_coe (h₂ i y)
    obtain ⟨i, hi⟩ := (Set.finite_iUnion h₃).infinite_compl.nonempty
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists] at hi
    -- so for this `i` there is an element `y` that is related to an element of each `E j`
    have h₄ : ∀ j, ∀ᶠ y in Filter.cofinite, ∃ g ∈ E j, R i g y := fun j => by
      refine (hπ.eventually_or ?_).resolve_right fun h => hi j ?_
      · have h₅ : L.DefinableOver (univ : Set U) fun y : Y => ∃ x : Fin D.n → U,
            (x ∈ D.carrier ∧ R i (D.proj x) y) ∧ x ∈ D.carrier ∧ D.proj x ∈ E j :=
          DefinableOver.exists_tuple (((hR i).comp (DefinableOver.snd.prodMk DefinableOver.fst)).and
            (DefinableOver.comp (definableOver_iff_definable.2 (hE j)) DefinableOver.snd))
        refine (congrArg (L.DefinableOver (univ : Set U)) ?_).mp h₅
        ext y
        constructor
        · rintro ⟨x, ⟨-, hx⟩, -, hx'⟩
          exact ⟨_, hx', hx⟩
        · rintro ⟨g, hg, hg'⟩
          obtain ⟨x, hx, rfl⟩ := D.surjOn (mem_univ g)
          exact ⟨x, ⟨hx, hg'⟩, hx, hg⟩
      · simpa using (h : {y | ¬ ¬ ∃ g ∈ E j, R i g y}.Finite)
    obtain ⟨y, hy⟩ := (Filter.eventually_all.2 h₄).exists
    choose g hg hg' using hy
    refine Set.encard_gt_iff_exists_fin.2 ⟨g, fun j j' hj h => ?_, hg'⟩ (h₂ i y)
    exact Set.disjoint_left.1 (hd hj) (hg j) (h ▸ hg j')
  · intro m S hS
    obtain ⟨J, -, hJk⟩ := Set.exists_subset_encard_eq (s := (univ : Set I))
      (k := ((k₀ + 1 : ℕ) : ℕ∞)) (by rw [Set.infinite_univ.encard_eq]; exact le_top)
    have hS' : L.IsDefinableSetOver (univ : Set U) S := isDefinableSetOver_iff_definable.2 hS
    -- for every `i` a bound for the finite sets of the elements `y` that are related to an element
    -- of a member of the family
    have h₃ : ∀ i, ∃ n : ℕ, ∀ c : Fin m → U,
        {y | ∃ g ∈ D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}, R i g y}.Finite →
        {y | ∃ g ∈ D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}, R i g y}.encard ≤ n := by
      intro i
      have h₄ : L.DefinableOver (univ : Set U) fun c : Fin m → U => {y : Y | ∃ x : Fin D.n → U,
          (x ∈ D.carrier ∧ R i (D.proj x) y) ∧ Sum.elim x c ∈ S} := by
        refine DefinableOver.ofPred (DefinableOver.exists_tuple (DefinableOver.and
          ((hR i).comp (DefinableOver.snd.prodMk (DefinableOver.snd.comp DefinableOver.fst))) ?_))
        fun_prop (disch := assumption)
      obtain ⟨n, hn⟩ := hπ.2 m _ h₄
      refine ⟨n, fun c hc => ?_⟩
      have h₅ : {y | ∃ g ∈ D.proj '' {x | x ∈ D.carrier ∧ Sum.elim x c ∈ S}, R i g y} =
          {y : Y | ∃ x : Fin D.n → U, (x ∈ D.carrier ∧ R i (D.proj x) y) ∧ Sum.elim x c ∈ S} := by
        ext y
        constructor
        · rintro ⟨_, ⟨x, ⟨hx, hxS⟩, rfl⟩, h⟩
          exact ⟨x, ⟨hx, h⟩, hxS⟩
        · rintro ⟨x, ⟨hx, h⟩, hxS⟩
          exact ⟨_, ⟨x, ⟨hx, hxS⟩, rfl⟩, h⟩
      rw [h₅] at hc ⊢
      refine (hn c).resolve_right fun h => ?_
      exact Set.infinite_univ ((hc.union (finite_of_encard_le_coe h)).subset fun y _ => em _)
    choose n hn using h₃
    obtain ⟨n', hn'⟩ := ((Set.finite_of_encard_eq_coe hJk).image n).bddAbove
    refine ⟨(k₀ + 1) * (n' * m₂), fun c => or_iff_not_imp_left.2 fun hc => ?_⟩
    have hc := Set.not_infinite.1 hc
    refine (Set.encard_le_encard (subset_iUnion_of_correspondence h₀ hJk _)).trans ?_
    push_cast
    refine Set.encard_biUnion_le_mul (by rw [hJk]; push_cast; rfl) fun i hi =>
      Set.encard_biUnion_le_mul ((hn i c ?_).trans ?_) fun y _ => h₂ i y
    · refine (hc.biUnion fun g _ => finite_of_encard_le_coe (h₁ i g)).subset ?_
      rintro y ⟨g, hg, hy⟩
      exact mem_iUnion₂.2 ⟨g, hg, hy⟩
    · exact_mod_cast hn' (mem_image_of_mem n hi)

end InterpGroup

end FirstOrder.Language
