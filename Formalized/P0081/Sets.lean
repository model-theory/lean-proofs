module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Equiv.Fintype
public import Formalized.P0081.Defs

/-!
# P0081: the second upper bound, by systems of finite sets

Let `2 ≤ k ≤ n`, and let `G` be a `K_k`-free graph with `n` vertices. We show that `G` has a
`K_k`-free EPPA witness with `n * (k (k - 1) - 1).choose (k - 1) ^ (n - 1).choose (k - 1)` vertices
(`P0081.hasWitness_sets`). The witness depends only on `k` and on the set `V` of vertices of `G`.

The construction is based on the representation of graphs by finite sets that B. Herwig and D.
Lascar used to prove Hrushovski's theorem that every finite graph has an EPPA witness (*Extending
partial automorphisms and the profinite topology on free groups*, Trans. Amer. Math. Soc. 352
(2000), 1985–2021, Section 4.1). There, a vertex is represented by the set of the edges that contain
it, and two vertices are adjacent if and only if their sets meet. Here we use pairs of vertices that
are not adjacent instead of edges, so that adjacent vertices have disjoint sets, and we do this for
every set of `k` vertices separately.

Let `U` be a set with `k (k - 1) - 1` elements. A vertex of the witness is a pair `(i, L)`, where
`i ∈ V` and `L` is a function that assigns to every `k`-element set `S ⊆ V` with `i ∈ S` a subset
`L S` of `U` with `k - 1` elements. In Lean, `L` is defined for all finite subsets `S` of `V`, and
`L S` is empty for the other ones. Two vertices `(i, L)` and `(j, M)` are adjacent if `i ≠ j` and
the sets `L S` and `M S` are disjoint for all `S`. Since `U` is too small for `k` pairwise disjoint
sets with `k - 1` elements, the witness is `K_k`-free.

To embed `G`, we give every pair `(i, j)` of distinct elements of `S` a label in `U`, such that
different pairs have different labels, except that `(i, j)` and `(j, i)` have the same label if `ij`
is not an edge. There are enough labels, because `S` contains two vertices that are not adjacent.
The vertex `i` is mapped to `(i, L)`, where `L S` is the set of the labels of all pairs `(i, j)`
with `j ∈ S \ {i}`.

Let `p` be a partial isomorphism of `G`, and extend it to a permutation `π` of `V`. If `i` and `i'`
are in the domain of `p`, then `(i, j)` and `(i', j')` have the same label with respect to `S` if
and only if their images under `π` have the same label with respect to `π S`. So there is a
permutation of `U` that maps the labels of all these pairs to the labels of their images. These
permutations and `π` give an automorphism of the witness.

In the paper on P0081, the set of `i` first gets one element for every `j ∈ S \ {i}` that is not
adjacent to `i`, and is then filled up with new elements; here these are the labels of the pairs
`(i, j)` where `ij` is an edge. In the paper, the permutations of `U` are found by counting, with
the argument of Herwig and Lascar. Here they are found directly.
-/

@[expose] public section

open Finset

namespace P0081

namespace Sets

variable {V : Type*} {k : ℕ}

/-- A set with `k (k - 1) - 1` elements. -/
abbrev U (k : ℕ) : Type := Fin (k * (k - 1) - 1)

/-- The number of elements of `L S` for a vertex `(i, L)` of the witness: it is `k - 1` if `S` has
`k` elements and contains `i`, and `0` otherwise. -/
def size [DecidableEq V] (k : ℕ) (i : V) (S : Finset V) : ℕ :=
  if i ∈ S ∧ #S = k then k - 1 else 0

/-- The vertices of the witness: the pairs `(i, L)`, where `i ∈ V`, and `L` assigns to every
`k`-element subset `S` of `V` with `i ∈ S` a subset of `U` with `k - 1` elements. For all other
finite subsets `S` of `V`, the set `L S` is empty. -/
def Vert (k : ℕ) (V : Type*) [DecidableEq V] : Type _ :=
  {x : V × (Finset V → Finset (U k)) // ∀ S, #(x.2 S) = size k x.1 S}

/-- The witness: `(i, L)` and `(j, M)` are adjacent if `i ≠ j` and the sets `L S` and `M S` are
disjoint for all `S`. -/
def witness (k : ℕ) (V : Type*) [DecidableEq V] : SimpleGraph (Vert k V) where
  Adj x y := x.1.1 ≠ y.1.1 ∧ ∀ S, Disjoint (x.1.2 S) (y.1.2 S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun S => (h.2 S).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### The number of vertices -/

/-- For every `i ∈ V`, the vertices `(i, L)` are the elements of a product of finite sets. -/
def vertEquiv (k : ℕ) (V : Type*) [DecidableEq V] :
    Vert k V ≃ Σ i : V, ∀ S : Finset V, {T : Finset (U k) // #T = size k i S} where
  toFun x := ⟨x.1.1, fun S => ⟨x.1.2 S, x.2 S⟩⟩
  invFun y := ⟨(y.1, fun S => (y.2 S).1), fun S => (y.2 S).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype V] [DecidableEq V] : Fintype (Vert k V) := Fintype.ofEquiv _ (vertEquiv k V).symm

/-- Every element of a set with `n` elements belongs to `(n - 1).choose (k - 1)` of its subsets with
`k` elements. -/
theorem card_filter_mem [Fintype V] [DecidableEq V] (hk : 1 ≤ k) (i : V) :
    #{S : Finset V | i ∈ S ∧ #S = k} = (Fintype.card V - 1).choose (k - 1) := by
  have h := card_filter_powersetCard_subset {i} univ k (subset_univ _) (by simpa using hk)
  rw [card_singleton, card_univ] at h
  rw [← h]
  congr 1
  ext S
  simp [and_comm]

/-- The number of vertices of the witness. -/
theorem card_vert [Fintype V] [DecidableEq V] (hk : 1 ≤ k) :
    Fintype.card (Vert k V) = Fintype.card V *
      ((k * (k - 1) - 1).choose (k - 1)) ^ (Fintype.card V - 1).choose (k - 1) := by
  rw [Fintype.card_congr (vertEquiv k V), Fintype.card_sigma]
  have h (i : V) : Fintype.card (∀ S : Finset V, {T : Finset (U k) // #T = size k i S}) =
      ((k * (k - 1) - 1).choose (k - 1)) ^ (Fintype.card V - 1).choose (k - 1) := by
    rw [Fintype.card_pi, ← card_filter_mem hk i, ← prod_const, prod_filter]
    refine prod_congr rfl fun S _ => ?_
    rw [Fintype.card_finset_len, Fintype.card_fin, size]
    split_ifs <;> simp
  simp [h]

/-! ### The witness contains no complete graph on `k` vertices -/

/-- The witness is `K_k`-free: the first components of `k` pairwise adjacent vertices would form a
set `S` with `k` elements, and the sets that these vertices assign to `S` would be `k` pairwise
disjoint subsets of `U` with `k - 1` elements each. -/
theorem cliqueFree_witness [DecidableEq V] (hk : 2 ≤ k) : (witness k V).CliqueFree k := by
  intro t ht
  have hinj : Set.InjOn (fun x : Vert k V => x.1.1) t := by
    intro x hx y hy hxy
    by_contra hne
    exact (ht.1 hx hy hne).1 hxy
  set S : Finset V := t.image fun x => x.1.1 with hS
  have hcard : #S = k := by rw [hS, card_image_of_injOn hinj, ht.2]
  have hdisj : (t : Set (Vert k V)).PairwiseDisjoint fun x => x.1.2 S :=
    fun x hx y hy hne => (ht.1 hx hy hne).2 S
  have h := card_biUnion hdisj
  rw [sum_congr rfl fun x hx => (x.2 S).trans
    (ite_eq_left ⟨mem_image_of_mem _ hx, hcard⟩), sum_const, ht.2, smul_eq_mul] at h
  have h' := h.symm.trans_le (card_le_univ _)
  rw [Fintype.card_fin] at h'
  have : 0 < k * (k - 1) := Nat.mul_pos (by lia) (by lia)
  lia

/-! ### Automorphisms of the witness -/

/-- For a permutation `π` of `V` and permutations `σ S` of `U`, one for every finite subset `S` of
`V`, this permutation maps `L` to the function `L'` with `L' (π S) = σ S (L S)`. -/
def moveSets (π : Equiv.Perm V) (σ : Finset V → Equiv.Perm (U k)) :
    Equiv.Perm (Finset V → Finset (U k)) :=
  π.finsetCongr.piCongr fun S => (σ S).finsetCongr

/-- The definition of `moveSets` as a formula: `L' (π S) = σ S (L S)`. -/
theorem moveSets_apply_map (π : Equiv.Perm V) (σ : Finset V → Equiv.Perm (U k))
    (L : Finset V → Finset (U k)) (S : Finset V) :
    moveSets π σ L (S.map π.toEmbedding) = (L S).map (σ S).toEmbedding :=
  Equiv.piCongr_apply_apply (W := fun _ => Finset (U k)) (Z := fun _ => Finset (U k)) π.finsetCongr
    (fun S => (σ S).finsetCongr) L S

/-- Every finite subset of `V` is the image of a finite subset under the permutation `π`. -/
theorem forall_finset_iff (π : Equiv.Perm V) {P : Finset V → Prop} :
    (∀ S, P S) ↔ ∀ S : Finset V, P (S.map π.toEmbedding) :=
  π.finsetCongr.forall_congr_right.symm

theorem size_map [DecidableEq V] (π : Equiv.Perm V) (i : V) (S : Finset V) :
    size k (π i) (S.map π.toEmbedding) = size k i S := by
  simp [size]

/-- If `(i, L)` is a vertex of the witness, then so is its image, and conversely. -/
theorem card_moveSets_iff [DecidableEq V] (π : Equiv.Perm V) (σ : Finset V → Equiv.Perm (U k))
    (i : V) (L : Finset V → Finset (U k)) :
    (∀ S, #(L S) = size k i S) ↔ ∀ S, #(moveSets π σ L S) = size k (π i) S := by
  refine .trans (forall_congr' fun S => ?_) (forall_finset_iff π).symm
  rw [moveSets_apply_map, card_map, size_map]

/-- The permutation `moveSets π σ` preserves the condition on disjoint sets in the definition of the
witness. -/
theorem disjoint_moveSets_iff (π : Equiv.Perm V) (σ : Finset V → Equiv.Perm (U k))
    (L M : Finset V → Finset (U k)) :
    (∀ S, Disjoint (moveSets π σ L S) (moveSets π σ M S)) ↔ ∀ S, Disjoint (L S) (M S) := by
  refine (forall_finset_iff π).trans (forall_congr' fun S => ?_)
  rw [moveSets_apply_map, moveSets_apply_map, disjoint_map]

/-- A permutation `π` of `V` and permutations `σ S` of `U`, one for every finite subset `S` of `V`,
give an automorphism of the witness. It maps `(i, L)` to `(π i, L')`, where
`L' (π S) = σ S (L S)`. -/
def autOf [DecidableEq V] (π : Equiv.Perm V) (σ : Finset V → Equiv.Perm (U k)) :
    witness k V ≃g witness k V where
  toEquiv := (π.prodCongr (moveSets π σ)).subtypeEquiv fun x => card_moveSets_iff π σ x.1 x.2
  map_rel_iff' := and_congr π.injective.ne_iff (disjoint_moveSets_iff π σ _ _)

/-! ### Labels for pairs -/

open Classical in
/-- The ordered pairs of elements of `V`, where `(i, j)` and `(j, i)` are identified if `ij` is not
an edge of `G`. -/
noncomputable def slot (G : SimpleGraph V) (i j : V) : Sym2 V ⊕ V × V :=
  if G.Adj i j then .inr (i, j) else .inl s(i, j)

theorem slot_eq_iff {G : SimpleGraph V} {i j i' j' : V} :
    slot G i j = slot G i' j' ↔ (i = i' ∧ j = j') ∨ (¬ G.Adj i j ∧ i = j' ∧ j = i') := by
  unfold slot
  split_ifs with h h' h'
  · simp [h]
  · simp only [false_iff]
    rintro (⟨rfl, rfl⟩ | ⟨h₁, -⟩)
    exacts [h' h, h₁ h]
  · simp only [false_iff]
    rintro (⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩)
    exacts [h h', h h'.symm]
  · simp [h]

/-- For every `k`-element subset `S` of `V`, the function `g S` gives labels in `U` to the ordered
pairs of distinct elements of `S`. Different pairs have different labels, except that `(i, j)` and
`(j, i)` have the same label if `ij` is not an edge of `G`. -/
def IsLabelling (G : SimpleGraph V) (g : Finset V → V → V → U k) : Prop :=
  ∀ S, #S = k → ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ i' ∈ S, ∀ j' ∈ S, i' ≠ j' →
    (g S i j = g S i' j' ↔ (i = i' ∧ j = j') ∨ (¬ G.Adj i j ∧ i = j' ∧ j = i'))

/-- If `G` is `K_k`-free, then the set `U` has enough elements for the labels. -/
theorem exists_isLabelling (hk : 2 ≤ k) {G : SimpleGraph V} (hG : G.CliqueFree k) :
    ∃ g : Finset V → V → V → U k, IsLabelling G g := by
  classical
  have hpos : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk (Nat.le_sub_one_of_lt hk)
  have : Nonempty (U k) := ⟨⟨0, by lia⟩⟩
  have hmem {S : Finset V} {i j : V} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
      (i, j) ∈ S.offDiag := mem_offDiag.2 ⟨hi, hj, hij⟩
  have key (S : Finset V) (hS : #S = k) : ∃ f : Sym2 V ⊕ V × V → U k,
      Set.InjOn f (S.offDiag.image fun q => slot G q.1 q.2) := by
    obtain ⟨a, ha, b, hb, hab, hadj⟩ : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra! h
      exact hG S ⟨fun x hx y hy hxy => h x hx y hy hxy, hS⟩
    have hlt : #(S.offDiag.image fun q => slot G q.1 q.2) < #S.offDiag := by
      refine card_image_le.lt_of_ne fun h => hab ?_
      exact congrArg Prod.fst (card_image_iff.1 h (hmem ha hb hab) (hmem hb ha hab.symm)
        (slot_eq_iff.2 (Or.inr ⟨hadj, rfl, rfl⟩)))
    rw [offDiag_card, hS, ← Nat.mul_sub_one] at hlt
    have hle : (S.offDiag.image fun q => slot G q.1 q.2 : Set (Sym2 V ⊕ V × V)).encard ≤
        (Set.univ : Set (U k)).encard := by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
      exact_mod_cast Nat.le_sub_one_of_lt hlt
    exact ((finite_toSet _).exists_injOn_of_encard_le hle).imp fun f hf => hf.2
  choose! f hf using key
  refine ⟨fun S i j => f S (slot G i j), fun S hS i hi j hj hij i' hi' j' hj' hij' => ?_⟩
  rw [(hf S hS).eq_iff, slot_eq_iff]
  · exact mem_image_of_mem (fun q => slot G q.1 q.2) (hmem hi hj hij)
  · exact mem_image_of_mem (fun q => slot G q.1 q.2) (hmem hi' hj' hij')

/-- The set that represents the element `i` of `S`: the labels of the pairs `(i, j)` with
`j ∈ S \ {i}`. It is empty if `S` does not have `k` elements or does not contain `i`. -/
def labels [DecidableEq V] (g : Finset V → V → V → U k) (i : V) (S : Finset V) : Finset (U k) :=
  if i ∈ S ∧ #S = k then (S.erase i).image (g S i) else ∅

section Labels

variable [DecidableEq V] {G : SimpleGraph V} {g : Finset V → V → V → U k} {i j : V} {S : Finset V}

theorem labels_of_mem (hi : i ∈ S) (hS : #S = k) : labels g i S = (S.erase i).image (g S i) :=
  ite_eq_left ⟨hi, hS⟩

/-- The sets that represent the elements of `S` have `k - 1` elements. -/
theorem IsLabelling.card_labels (hg : IsLabelling G g) (i : V) (S : Finset V) :
    #(labels g i S) = size k i S := by
  unfold labels size
  split_ifs with h
  · rw [card_image_of_injOn, card_erase_of_mem h.1, h.2]
    intro a ha b hb hab
    rw [mem_coe, mem_erase] at ha hb
    rcases (hg S h.2 i h.1 a ha.2 ha.1.symm i h.1 b hb.2 hb.1.symm).1 hab with h' | h'
    exacts [h'.2, absurd h'.2.1.symm hb.1]
  · exact card_empty

/-- Adjacent vertices are represented by disjoint sets. -/
theorem IsLabelling.disjoint_labels (hg : IsLabelling G g) (h : G.Adj i j) (S : Finset V) :
    Disjoint (labels g i S) (labels g j S) := by
  unfold labels
  split_ifs with hi hj
  · rw [disjoint_left]
    simp only [mem_image, mem_erase]
    rintro _ ⟨a, ⟨hai, haS⟩, rfl⟩ ⟨b, ⟨hbj, hbS⟩, hab⟩
    rcases (hg S hi.2 j hj.1 b hbS hbj.symm i hi.1 a haS hai.symm).1 hab with h' | h'
    · exact h.ne h'.1.symm
    · exact h'.1 (h'.2.2 ▸ h.symm)
  all_goals simp

/-- Two different elements of `S` that are not adjacent are represented by sets that meet. -/
theorem IsLabelling.not_disjoint_labels (hg : IsLabelling G g) (hij : i ≠ j) (h : ¬ G.Adj i j)
    (hS : #S = k) (hi : i ∈ S) (hj : j ∈ S) : ¬ Disjoint (labels g i S) (labels g j S) := by
  rw [labels_of_mem hi hS, labels_of_mem hj hS, not_disjoint_iff]
  refine ⟨g S i j, mem_image_of_mem _ (mem_erase.2 ⟨hij.symm, hj⟩),
    mem_image.2 ⟨i, mem_erase.2 ⟨hij, hi⟩, ?_⟩⟩
  exact (hg S hS j hj i hi hij.symm i hi j hj hij).2 (Or.inr ⟨fun h' => h h'.symm, rfl, rfl⟩)

/-- If two families `a` and `b` of elements of a finite set have the same coincidences, then a
permutation of the set maps `a` to `b`. -/
theorem exists_perm_of_eq_iff_eq {ι U : Type*} [Finite U] (a b : ι → U)
    (h : ∀ x y, a x = a y ↔ b x = b y) : ∃ σ : Equiv.Perm U, ∀ x, σ (a x) = b x := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun u : Set.range a => (u : U))
    (fun u => b u.2.choose) Subtype.val_injective fun u v huv => Subtype.ext
      (u.2.choose_spec.symm.trans (((h _ _).2 huv).trans v.2.choose_spec))
  exact ⟨σ, fun x => (hσ ⟨a x, x, rfl⟩).trans
    ((h _ _).1 (Exists.choose_spec (⟨x, rfl⟩ : ∃ y, a y = a x)))⟩

/-- Let `π` be a permutation of `V` whose restriction to `A` is an isomorphism between two induced
subgraphs of `G`. For every `S` there is a permutation of `U` that maps the sets that represent the
elements of `S ∩ A` to the sets that represent their images in `π S`. -/
theorem IsLabelling.exists_perm (hg : IsLabelling G g) (π : Equiv.Perm V) (A : Set V)
    (hπ : ∀ i ∈ A, ∀ j ∈ A, (G.Adj (π i) (π j) ↔ G.Adj i j)) (S : Finset V) :
    ∃ σ : Equiv.Perm (U k), ∀ i ∈ A,
      (labels g i S).map σ.toEmbedding = labels g (π i) (S.map π.toEmbedding) := by
  by_cases hS : #S = k
  swap
  · exact ⟨1, fun i _ => by simp [labels, hS]⟩
  have hS' : #(S.map π.toEmbedding) = k := by rw [card_map, hS]
  have hmem {i : V} (hi : i ∈ S) : π i ∈ S.map π.toEmbedding := mem_map_of_mem _ hi
  obtain ⟨σ, hσ⟩ := exists_perm_of_eq_iff_eq
    (fun x : {x : V × V // x.1 ∈ A ∧ x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2} => g S x.1.1 x.1.2)
    (fun x => g (S.map π.toEmbedding) (π x.1.1) (π x.1.2)) (by
      rintro ⟨⟨i, j⟩, hiA, hi, hj, hij⟩ ⟨⟨i', j'⟩, hiA', hi', hj', hij'⟩
      dsimp only at *
      rw [hg S hS i hi j hj hij i' hi' j' hj' hij',
        hg _ hS' _ (hmem hi) _ (hmem hj) (π.injective.ne hij) _ (hmem hi') _ (hmem hj')
          (π.injective.ne hij')]
      simp only [π.injective.eq_iff]
      refine or_congr_right (and_congr_left ?_)
      rintro ⟨-, rfl⟩
      rw [hπ i hiA j hiA'])
  refine ⟨σ, fun i hi => ?_⟩
  by_cases hiS : i ∈ S
  swap
  · simp [labels, hiS]
  have herase : (S.map π.toEmbedding).erase (π i) = (S.erase i).image π :=
    (map_erase π.toEmbedding S i).symm.trans (map_eq_image _ _)
  rw [labels_of_mem hiS hS, labels_of_mem (hmem hiS) hS', herase, map_eq_image, image_image,
    image_image]
  refine image_congr fun j hj => ?_
  rw [mem_coe, mem_erase] at hj
  exact hσ ⟨(i, j), hi, hiS, hj.2, hj.1.symm⟩

end Labels

/-! ### The embedding of `G` -/

section Embedding

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {g : Finset V → V → V → U k}

/-- The embedding of `G` into the witness that maps `i` to `(i, L)`, where `L S` is the set that
represents `i` in `S`. -/
def embedding (hk : 2 ≤ k) (hV : k ≤ Fintype.card V) (hg : IsLabelling G g) :
    G ↪g witness k V where
  toFun i := ⟨(i, labels g i), hg.card_labels i⟩
  inj' _ _ h := congrArg (fun x : Vert k V => x.1.1) h
  map_rel_iff' {i j} := by
    refine ⟨?_, fun h => ⟨h.ne, hg.disjoint_labels h⟩⟩
    rintro ⟨hij : i ≠ j, h : ∀ S, Disjoint (labels g i S) (labels g j S)⟩
    by_contra hadj
    obtain ⟨S, hS, hcard⟩ :=
      exists_superset_card_eq (s := {i, j}) (n := k) (by rwa [card_pair hij]) hV
    exact hg.not_disjoint_labels hij hadj hcard (hS (by simp)) (hS (by simp)) (h S)

/-- Every isomorphism between two induced subgraphs of `G` extends to an automorphism of the
witness. -/
theorem isWitness_embedding (hk : 2 ≤ k) (hV : k ≤ Fintype.card V) (hg : IsLabelling G g) :
    IsWitness G (witness k V) (embedding hk hV hg) := by
  intro A B p
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (fun a : A => (a : V)) (fun a => (p a : V))
    Subtype.val_injective (Subtype.val_injective.comp p.injective)
  have hadj : ∀ i ∈ A, ∀ j ∈ A, (G.Adj (π i) (π j) ↔ G.Adj i j) := fun i hi j hj => by
    rw [hπ ⟨i, hi⟩, hπ ⟨j, hj⟩]
    exact p.map_adj_iff (v := ⟨i, hi⟩) (w := ⟨j, hj⟩)
  choose σ hσ using hg.exists_perm π A hadj
  refine ⟨autOf π σ, fun a => Subtype.ext (Prod.ext (hπ a) (funext ?_))⟩
  rw [forall_finset_iff π]
  intro S
  refine (moveSets_apply_map π σ (labels g a) S).trans ((hσ S a a.2).trans ?_)
  rw [hπ a]
  rfl

end Embedding

end Sets

/-- **The second upper bound.** Let `2 ≤ k ≤ n`. Every `K_k`-free graph with `n` vertices has a
`K_k`-free EPPA witness with `n * (k (k - 1) - 1).choose (k - 1) ^ (n - 1).choose (k - 1)`
vertices. -/
theorem hasWitness_sets {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree k) :
    HasWitness k G (n * ((k * (k - 1) - 1).choose (k - 1)) ^ (n - 1).choose (k - 1)) := by
  obtain ⟨g, hg⟩ := Sets.exists_isLabelling hk hG
  have hn' : k ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have h := HasWitness.of_isWitness (Sets.embedding hk hn' hg) (Sets.cliqueFree_witness hk)
    (Sets.isWitness_embedding hk hn' hg)
  rwa [Sets.card_vert (one_le_two.trans hk), Fintype.card_fin] at h

end P0081
