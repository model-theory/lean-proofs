module

public import Formalized.P0095.Structures

/-!
# P0095: almost equal sets, and structures with few definable sets

Two subsets of a set `M` are *almost equal* if their symmetric difference is finite
(`P0095.AlmostEqual`). This is an equivalence relation, and so every family of subsets of `M` falls
into classes (`P0095.almostEqualClasses`). Let `M` be an infinite structure. Definable means
definable with parameters.

* `M` is minimal if and only if every definable subset of `M` is almost equal to the empty set or to
  `M` (`P0095.isMinimal_iff_almostEqual`). So `M` is minimal if and only if its definable subsets
  fall into exactly two classes (`P0095.isMinimal_iff_encard_classes_eq_two`).
* `M` is *`d`-minimal* if it cannot be divided into more than `d` infinite definable sets
  (`P0095.IsDMinimal`). The minimal structures are the `1`-minimal structures
  (`P0095.isDMinimal_one_iff`). The definable subsets of a `d`-minimal structure fall into at most
  `2 ^ d` classes (`P0095.IsDMinimal.encard_classes_le`). Conversely, if they fall into only
  finitely many classes, then `M` is `d`-minimal for some `d`
  (`P0095.finite_classes_iff_exists_isDMinimal`).

The `d`-minimal structures are due to B. Poizat, *Quelques tentatives de définir une notion générale
de groupes et de corps de dimension un et de déterminer leurs propriétés algébriques*, Confluentes
Math. 1 (2009), 111–122, Section 3. The paper *Minimal fields are algebraically closed* states these
facts before its proposition on fields with few definable sets. This proposition is proved in
`Formalized.P0095.FewSets`.

The proof of the last two statements is as follows. Let `M` be `d`-minimal. We divide `M` into
infinite definable sets such that the number `k ≤ d` of the parts is as large as possible. Then
every definable set contains almost all or almost no elements of each part. Otherwise we could
divide this part into two parts (`P0095.IsDMinimal.exists_division`). So every definable set is
almost equal to the union of some of the parts, and there are at most `2 ^ k` classes. Conversely,
if `M` is divided into `k` infinite definable sets, then the unions of some of them lie in `2 ^ k`
different classes.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Set

universe u v w

namespace P0095

/-! ### Almost equality -/

section AlmostEqual

variable {M : Type w} {X Y : Set M}

/-- Two subsets `X` and `Y` of `M` are *almost equal* if their symmetric difference is finite. -/
def AlmostEqual (X Y : Set M) : Prop := (symmDiff X Y).Finite

/-- Two sets are almost equal if and only if all but finitely many elements lie in both of them or
in none of them. -/
theorem almostEqual_iff : AlmostEqual X Y ↔ ∀ᶠ x in cofinite, (x ∈ X ↔ x ∈ Y) := by
  rw [eventually_cofinite]
  refine iff_of_eq (congrArg Set.Finite (Set.ext fun x => ?_))
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq]
  tauto

/-- A set is almost equal to the empty set if and only if it is finite. -/
theorem almostEqual_empty_iff : AlmostEqual X ∅ ↔ X.Finite := by
  rw [AlmostEqual, ← Set.bot_eq_empty, symmDiff_bot]

/-- A subset of `M` is almost equal to `M` if and only if it is cofinite. -/
theorem almostEqual_univ_iff : AlmostEqual X univ ↔ Xᶜ.Finite := by
  rw [AlmostEqual, ← Set.top_eq_univ, symmDiff_top]
  rfl

/-- Almost equality is an equivalence relation. -/
def almostEqualSetoid (M : Type w) : Setoid (Set M) where
  r := AlmostEqual
  iseqv := by
    refine ⟨fun X => ?_, fun {X Y} h => ?_, fun {X Y Z} h h' => ?_⟩
    · exact almostEqual_iff.2 (.of_forall fun x => Iff.rfl)
    · exact almostEqual_iff.2 ((almostEqual_iff.1 h).mono fun x hx => hx.symm)
    · exact almostEqual_iff.2 (((almostEqual_iff.1 h).and (almostEqual_iff.1 h')).mono
        fun x hx => hx.1.trans hx.2)

/-- The *classes* of a family `𝓕` of subsets of `M`: the equivalence classes of the members of `𝓕`
with respect to almost equality. -/
def almostEqualClasses (𝓕 : Set (Set M)) : Set (Quotient (almostEqualSetoid M)) :=
  Quotient.mk _ '' 𝓕

/-- The members of a family `𝓕` fall into only finitely many classes if and only if there are
finitely many sets such that every member of `𝓕` is almost equal to one of them. -/
theorem finite_classes_iff {𝓕 : Set (Set M)} : (almostEqualClasses 𝓕).Finite ↔
    ∃ 𝒞 : Set (Set M), 𝒞.Finite ∧ ∀ X ∈ 𝓕, ∃ C ∈ 𝒞, AlmostEqual X C := by
  constructor
  · intro h
    refine ⟨Quotient.out '' almostEqualClasses 𝓕, h.image _, fun X hX => ?_⟩
    exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hX),
      (almostEqualSetoid M).symm (Quotient.mk_out (s := almostEqualSetoid M) X)⟩
  · rintro ⟨𝒞, h𝒞, h⟩
    refine (h𝒞.image (Quotient.mk (almostEqualSetoid M))).subset ?_
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨C, hC, hXC⟩ := h X hX
    exact ⟨C, hC, (Quotient.sound hXC).symm⟩

end AlmostEqual

/-! ### Structures that cannot be divided into many infinite definable sets -/

section DMinimal

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- An infinite structure is minimal if and only if every definable subset of it is almost equal to
the empty set or to the whole structure. -/
theorem isMinimal_iff_almostEqual [Infinite M] : L.IsMinimal M ↔
    ∀ X : Set M, (univ : Set M).Definable₁ L X → AlmostEqual X ∅ ∨ AlmostEqual X univ := by
  simp only [almostEqual_empty_iff, almostEqual_univ_iff]
  exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

/-- An infinite structure is minimal if and only if its definable subsets fall into exactly two
classes. These are the class of the empty set and the class of the whole structure. -/
theorem isMinimal_iff_encard_classes_eq_two [Infinite M] : L.IsMinimal M ↔
    (almostEqualClasses {X : Set M | (univ : Set M).Definable₁ L X}).encard = 2 := by
  let c (X : Set M) := Quotient.mk (almostEqualSetoid M) X
  have hne : c ∅ ≠ c univ := fun h => by
    have h' : AlmostEqual (∅ : Set M) univ := Quotient.exact h
    exact infinite_univ (by simpa using almostEqual_univ_iff.1 h')
  have hsub : {c ∅, c univ} ⊆ almostEqualClasses {X : Set M | (univ : Set M).Definable₁ L X} := by
    refine Set.insert_subset ?_ (singleton_subset_iff.2 ?_) <;> refine mem_image_of_mem _ ?_
    · exact definableMap_iff_definable₁.1 (DefinableMap.const_prop False)
    · exact definableMap_iff_definable₁.1 (DefinableMap.const_prop True)
  rw [isMinimal_iff_almostEqual]
  constructor
  · intro h
    refine encard_eq_two.2 ⟨c ∅, c univ, hne, Subset.antisymm ?_ hsub⟩
    rintro _ ⟨X, hX, rfl⟩
    exact (h X hX).imp Quotient.sound Quotient.sound
  · intro h X hX
    have heq := (Set.toFinite {c ∅, c univ}).eq_of_subset_of_encard_le hsub
      (by rw [h, encard_pair hne])
    have hc : c X ∈ ({c ∅, c univ} : Set _) := heq ▸ mem_image_of_mem _ hX
    exact hc.imp Quotient.exact Quotient.exact

/-- Let `d` be a natural number. A structure `M` is *`d`-minimal* if it is infinite and cannot be
divided into more than `d` infinite definable sets: if `M` is the union of `k` pairwise disjoint
infinite definable subsets, then `k ≤ d`. -/
def IsDMinimal (L : Language.{u, v}) (d : ℕ) (M : Type w) [L.Structure M] : Prop :=
  Infinite M ∧ ∀ (k : ℕ) (Y : Fin k → Set M),
    (∀ i, (univ : Set M).Definable₁ L (Y i) ∧ (Y i).Infinite) →
      (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) → ⋃ i, Y i = univ → k ≤ d

/-- The minimal structures are the `1`-minimal structures. -/
theorem isDMinimal_one_iff : IsDMinimal L 1 M ↔ L.IsMinimal M := by
  constructor
  · refine fun h => ⟨h.1, fun D hD => ?_⟩
    by_contra! hc
    have hD' : L.DefinableMap M (· ∈ D) := definableMap_iff_definable₁.2 hD
    have := h.2 2 ![D, Dᶜ] ?_ ?_ ?_
    · omega
    · exact Fin.forall_fin_two.2 ⟨⟨hD, hc.1⟩, definableMap_iff_definable₁.1 hD'.not, hc.2⟩
    · simp [Fin.forall_fin_two, disjoint_compl_left, disjoint_compl_right]
    · ext x
      simp [Fin.exists_fin_two, em]
  · intro h
    refine ⟨h.1, fun k Y hY hdisj hcov => ?_⟩
    by_contra! hk
    refine (h.2 _ (hY ⟨0, by omega⟩).1).elim (hY _).2 fun hfin => (hY ⟨1, hk⟩).2 (hfin.subset ?_)
    exact (hdisj _ _ (by simp)).subset_compl_left

/-- Let `M` be a `d`-minimal structure. Then `M` can be divided into at most `d` definable sets such
that every definable set contains almost all or almost no elements of each of them. -/
theorem IsDMinimal.exists_division {d : ℕ} (h : IsDMinimal L d M) :
    ∃ (k : ℕ) (Y : Fin k → Set M), k ≤ d ∧ ⋃ i, Y i = univ ∧
      ∀ Z : Set M, (univ : Set M).Definable₁ L Z → ∀ i, (Y i ∩ Z).Finite ∨ (Y i \ Z).Finite := by
  classical
  have := h.1
  -- We take a division into infinite definable sets with the greatest number of parts.
  let P (k : ℕ) : Prop := ∃ Y : Fin k → Set M,
    (∀ i, (univ : Set M).Definable₁ L (Y i) ∧ (Y i).Infinite) ∧
      (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) ∧ ⋃ i, Y i = univ
  have hle (k : ℕ) : P k → k ≤ d := fun ⟨Y, h₁, h₂, h₃⟩ => h.2 k Y h₁ h₂ h₃
  have h1 : P 1 := by
    refine ⟨fun _ => univ, fun _ => ⟨?_, infinite_univ⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const univ⟩
    exact definableMap_iff_definable₁.1 (DefinableMap.const_prop True)
  obtain ⟨Y, hY, hdisj, hcov⟩ : P (Nat.findGreatest P d) := Nat.findGreatest_spec (hle 1 h1) h1
  refine ⟨_, Y, Nat.findGreatest_le d, hcov, fun Z hZ i => ?_⟩
  -- If the conclusion fails for the part `Y i`, then this part can be divided into two parts.
  by_contra! hc
  have hZ' : L.DefinableMap M (· ∈ Z) := definableMap_iff_definable₁.2 hZ
  have hY' (j) : L.DefinableMap M (· ∈ Y j) := definableMap_iff_definable₁.2 (hY j).1
  have hP : P (Nat.findGreatest P d + 1) := by
    refine ⟨Fin.cons (Y i ∩ Z) fun j => Y j \ (Y i ∩ Z), Fin.forall_fin_succ.2 ⟨⟨?_, hc.1⟩,
      fun j => ⟨?_, ?_⟩⟩, Fin.forall_fin_succ.2 ⟨Fin.forall_fin_succ.2 ⟨fun hne => absurd rfl hne,
        fun j _ => disjoint_sdiff_right⟩, fun j => Fin.forall_fin_succ.2
          ⟨fun _ => disjoint_sdiff_left, fun j' hne => ?_⟩⟩, ?_⟩
    · exact definableMap_iff_definable₁.1 ((hY' i).and hZ')
    · exact definableMap_iff_definable₁.1 ((hY' j).and ((hY' i).and hZ').not)
    · rw [Fin.cons_succ]
      rcases eq_or_ne j i with rfl | hji
      · rw [sdiff_self_inter]
        exact hc.2
      · rw [((hdisj _ _ hji).mono_right inter_subset_left).sdiff_eq_left]
        exact (hY j).2
    · exact (hdisj _ _ fun hjj' => hne (congrArg _ hjj')).mono sdiff_subset sdiff_subset
    · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x)
      by_cases hx : x ∈ Y i ∩ Z
      exacts [⟨0, hx⟩, ⟨j.succ, hj, hx⟩]
  exact absurd (Nat.le_findGreatest (hle _ hP) hP) (by omega)

/-- The definable subsets of a `d`-minimal structure fall into at most `2 ^ d` classes with respect
to almost equality. -/
theorem IsDMinimal.encard_classes_le {d : ℕ} (h : IsDMinimal L d M) :
    (almostEqualClasses {X : Set M | (univ : Set M).Definable₁ L X}).encard ≤ 2 ^ d := by
  classical
  obtain ⟨k, Y, hk, hcov, hY⟩ := h.exists_division
  -- Every definable set is almost equal to a union of some parts.
  have hsub : almostEqualClasses {X : Set M | (univ : Set M).Definable₁ L X} ⊆
      range fun I : Set (Fin k) => Quotient.mk (almostEqualSetoid M) (⋃ i ∈ I, Y i) := by
    rintro _ ⟨Z, hZ, rfl⟩
    refine ⟨{i | (Y i \ Z).Finite}, Quotient.sound (s := almostEqualSetoid M) ?_⟩
    have hfin (i) : (if (Y i \ Z).Finite then Y i \ Z else Y i ∩ Z).Finite := by
      split_ifs with hi
      exacts [hi, (hY Z hZ i).resolve_right hi]
    refine (finite_iUnion hfin).subset fun x hx => Set.mem_iUnion.2 ?_
    simp only [Set.mem_symmDiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx
    rcases hx with ⟨⟨i, hi, hx⟩, hxZ⟩ | ⟨hxZ, hx⟩
    · exact ⟨i, by rw [ite_eq_left hi]; exact ⟨hx, hxZ⟩⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x)
      exact ⟨i, by rw [ite_eq_right fun h' => hx ⟨i, h', hi⟩]; exact ⟨hi, hxZ⟩⟩
  refine (encard_le_encard hsub).trans ?_
  rw [← image_univ]
  refine (encard_image_le _ _).trans ?_
  rw [encard_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_set,
    Fintype.card_fin]
  exact_mod_cast Nat.pow_le_pow_right two_pos hk

/-- The definable subsets of an infinite structure fall into only finitely many classes with respect
to almost equality if and only if the structure is `d`-minimal for some `d`. -/
theorem finite_classes_iff_exists_isDMinimal [Infinite M] :
    (almostEqualClasses {X : Set M | (univ : Set M).Definable₁ L X}).Finite ↔
      ∃ d, IsDMinimal L d M := by
  constructor
  · intro hfin
    refine ⟨(almostEqualClasses {X : Set M | (univ : Set M).Definable₁ L X}).ncard, inferInstance,
      fun k Y hY hdisj hcov => ?_⟩
    -- The `2 ^ k` unions of some of the parts lie in different classes.
    let f (I : Set (Fin k)) := Quotient.mk (almostEqualSetoid M) (⋃ i ∈ I, Y i)
    have hf : Function.Injective f := by
      have key (I J : Set (Fin k)) (hIJ : f I = f J) : I ⊆ J := by
        intro i hi
        by_contra hiJ
        have h : AlmostEqual (⋃ i ∈ I, Y i) (⋃ i ∈ J, Y i) := Quotient.exact hIJ
        refine (hY i).2 (h.subset fun x hx => Or.inl ⟨mem_biUnion hi hx, fun hx' => ?_⟩)
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
        have hij : i ≠ j := fun hij => hiJ (hij ▸ hj)
        exact Set.disjoint_left.1 (hdisj _ _ hij) hx hxj
      exact fun I J hIJ => (key I J hIJ).antisymm (key J I hIJ.symm)
    have hsub : range f ⊆ almostEqualClasses {X : Set M | (univ : Set M).Definable₁ L X} := by
      rintro _ ⟨I, rfl⟩
      have h (i) : L.DefinableMap M (· ∈ Y i) := definableMap_iff_definable₁.2 (hY i).1
      have hI : L.DefinableMap M (· ∈ ⋃ i ∈ I, Y i) := by
        simp only [Set.mem_iUnion, exists_prop]
        exact .exists_finite fun i => (DefinableMap.const_prop _).and (h i)
      exact ⟨_, definableMap_iff_definable₁.1 hI, rfl⟩
    have h2 := ncard_le_ncard hsub hfin
    rw [ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_set,
      Fintype.card_fin] at h2
    exact Nat.lt_two_pow_self.le.trans h2
  · rintro ⟨d, h⟩
    exact Set.finite_of_encard_le_coe (k := 2 ^ d) (by exact_mod_cast h.encard_classes_le)

end DMinimal

/-! ### Uniformly definable families -/

section Families

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Suppose that, for every formula `φ(x, y)`, the sets `φ(M, c)` fall into only finitely many
classes. Then the sets `Φ c` fall into only finitely many classes for every definable map `Φ` from
tuples to subsets of `M`. The formulas have no parameters, but `Φ` may be defined with parameters:
they become variables of the formula. -/
theorem finite_classes_range_of_definableMap
    (h : ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)), (almostEqualClasses
      (range fun c : Fin n → M => {x : M | φ.Realize (Sum.elim (fun _ => x) c)})).Finite)
    {α : Type} [Finite α] {Φ : (α → M) → Set M} (hΦ : L.DefinableMap M Φ) :
    (almostEqualClasses (range Φ)).Finite := by
  have hS : L.DefinableMap M fun w : Fin 1 ⊕ α → M => w (.inl 0) ∈ Φ fun i => w (.inr i) :=
    .mem (hΦ.comp (by fun_prop)) (by fun_prop)
  obtain ⟨m, d, ψ, hψ⟩ := exists_formula_of_definable (L := L) (J := Unit)
    fun _ => definableMap_iff_definable.1 hS
  let e := Finite.equivFin (Fin m ⊕ α)
  let r : Fin m ⊕ (Fin 1 ⊕ α) → Fin 1 ⊕ Fin (Nat.card (Fin m ⊕ α)) :=
    Sum.elim (fun i => .inr (e (.inl i))) (Sum.map id fun i => e (.inr i))
  refine (h _ ((ψ ()).relabel r)).subset (image_mono ?_)
  rintro _ ⟨c, rfl⟩
  refine ⟨Sum.elim d c ∘ e.symm, Set.ext fun x => ?_⟩
  have hx : x ∈ Φ c ↔ (ψ ()).Realize (Sum.elim d (Sum.elim (fun _ => x) c)) :=
    hψ () (Sum.elim (fun _ => x) c)
  rw [hx, Set.mem_ofPred_eq, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  rcases i with i | i | i <;> simp [r]

end Families

end P0095
