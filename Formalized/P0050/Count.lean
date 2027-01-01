module

public import Formalized.P0050.Game
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# P0050: there are no large patterns of two formulas

Let `G` be a graph with the properties `P0050.IsFamily`, and let `φ(x; y)` and `ψ(x; z)` be formulas
in the language of graphs, where `x` is a single variable. We show that there is a number `N` such
that `G` contains no pattern of these two formulas with `N` rows and `N` columns
(`P0050.IsFamily.exists_not_hasGrid`). The file `Formalized.P0050.Transfer` deduces from this that
the theory of `G` is dp-minimal.

The proof counts types over finite sets. Let `K` be the set of all vertices of index less than `D`,
and let `A` be a strong finite set that contains `K`. For a vertex `x` we ask whether `x` is reached
from an element `y` of `A` by a path of `t ≤ 2 ^ k` new vertices. Such a pair `(y, t)`, or the
information that there is no such pair, is called a *place* of `x` over `A` (`P0050.Code`).

* `P0050.mem_unarySet_iff_of_code`: a place of `x` over `A` decides all formulas of quantifier rank
  at most `k` with parameters in `A`.
* `P0050.IsFamily.exists_code`: every vertex outside `K` has one of at most
  `|A \ K| * (2 ^ k + 1) + 1` places over `A`.

Now take `n` rows and `n` columns of a large pattern such that no vertex of `K` occurs in these
rows. Their parameters lie in a strong set `A` for which `|A \ K|` is at most a constant times `n`
(`P0050.IsFamily.exists_strong`). The `n ^ 2` elements of the pattern in these rows and columns have
different types over `A`, hence different places. So `n` is bounded.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0050

open scoped Classical

variable {M : Type*} {G : SimpleGraph M} {idx : M → ℕ} {A K : Finset M} {S : Finset (M × M)}
  {x x' y y' : M} {D r s k l : ℕ}

/-! ### Places of vertices over a strong set -/

/-- `Code G A l x o` says that `o` describes a *place* of the vertex `x` over the set `A`: either
`x` is reached from `y ∈ A` by a path of `t ≤ l` new vertices, and `o = some (y, t)`, or `x` is not
reached in this way from any element of `A`, and `o = none`. The elements of `A` are reached from
themselves with `t = 0`. We do not need that the pair `(y, t)` is unique. -/
def Code (G : SimpleGraph M) (A : Finset M) (l : ℕ) (x : M) : Option (M × ℕ) → Prop
  | some (y, t) => y ∈ A ∧ t ≤ l ∧ ∃ C, Reach G A y t x C
  | none => ∀ y ∈ A, ∀ t ≤ l, ∀ C, ¬ Reach G A y t x C

/-- Let `K` be the set of all vertices of index less than `D`. A vertex outside `K` is not reached
from an element of `K`, because all vertices of a path have the same index. So it has one of
`|A \ K| * (l + 1) + 1` places over `A`. -/
theorem IsFamily.exists_code (h : IsFamily G idx) (hK : ∀ x, x ∈ K ↔ idx x < D) (A : Finset M)
    (l : ℕ) (hx : x ∉ K) :
    ∃ o ∈ Finset.insertNone ((A \ K) ×ˢ Finset.range (l + 1)), Code G A l x o := by
  by_cases hr : ∃ y ∈ A, ∃ t ≤ l, ∃ C, Reach G A y t x C
  · obtain ⟨y, hy, t, ht, C, hC⟩ := hr
    have hyK : y ∉ K := by rwa [hK, ← h.idx_eq_of_reach hC, ← hK]
    exact ⟨some (y, t), Finset.some_mem_insertNone.2 (Finset.mem_product.2
      ⟨Finset.mem_sdiff.2 ⟨hy, hyK⟩, Finset.mem_range_succ_iff.2 ht⟩), hy, ht, C, hC⟩
  · push Not at hr
    exact ⟨none, Finset.none_mem_insertNone, hr⟩

/-- The identity of a strong set that contains all vertices of index less than `D` is a position. -/
theorem good_diag (hK : ∀ x, x ∈ K ↔ idx x < D) (hKA : K ⊆ A) (hA : Strong G r A) :
    Good G idx D r A.diag where
  eq_iff p hp q hq := by rw [(Finset.mem_diag.1 hp).2, (Finset.mem_diag.1 hq).2]
  adj_iff p hp q hq := by rw [(Finset.mem_diag.1 hp).2, (Finset.mem_diag.1 hq).2]
  diag x hx := Finset.mem_diag.2 ⟨hKA ((hK x).2 hx), rfl⟩
  strong_fst := by simpa using hA
  strong_snd := by simpa using hA

/-- Two paths of the same length that start at corresponding vertices, one out of the domain and one
out of the range, can be added to a position. -/
theorem Good.follow₂ (hy : (y, y') ∈ S) (t : ℕ) :
    ∀ {x x' : M} {C C' : Finset M}, Reach G (S.image Prod.fst) y t x C →
      Reach G (S.image Prod.snd) y' t x' C' → ∀ r, Good G idx D (r + t) S →
        ∃ S', S ⊆ S' ∧ (x, x') ∈ S' ∧ Good G idx D r S' ∧ S'.image Prod.fst = C ∧
          S'.image Prod.snd = C' ∧ S'.card ≤ S.card + t := by
  induction t with
  | zero =>
    intro x x' C C' h h' r hS
    cases h
    cases h'
    exact ⟨S, subset_rfl, hy, hS, rfl, rfl, le_rfl⟩
  | succ t ih =>
    intro x x' C C' h h' r hS
    cases h with
    | succ h hadj hx =>
      cases h' with
      | succ h' hadj' hx' =>
        obtain ⟨S', h₁, h₂, h₃, rfl, rfl, h₄⟩ := ih h h' (r + 1) (hS.mono (by omega))
        refine ⟨insert (x, x') S', h₁.trans (Finset.subset_insert _ _),
          Finset.mem_insert_self _ _, h₃.attach h₂ hx hx' hadj hadj', Finset.image_insert _ _ _,
          Finset.image_insert _ _ _, ?_⟩
        have := Finset.card_insert_le (x, x') S'
        omega

/-- If two vertices `x` and `x'` have a common place over the strong set `A`, then there is a
position that contains the pair `(x, x')` and the identity of `A`. -/
theorem exists_good_of_code (h : IsFamily G idx) (hK : ∀ x, x ∈ K ↔ idx x < D) (hKA : K ⊆ A)
    (hA : Strong G (2 * s + 1) A) (hsD : s + 1 ≤ D) {o : Option (M × ℕ)}
    (hx : Code G A (s + 1) x o) (hx' : Code G A (s + 1) x' o) :
    ∃ S : Finset (M × M), A.diag ⊆ S ∧ (x, x') ∈ S ∧ Good G idx D s S ∧
      S.card ≤ A.card + (s + 1) := by
  have hS := good_diag hK hKA hA
  have hfst : A.diag.image Prod.fst = A := by simp
  have hsnd : A.diag.image Prod.snd = A := by simp
  have hcard : A.diag.card = A.card := A.diag_card
  obtain _ | ⟨y, t⟩ := o
  · -- Both vertices are free over `A`.
    have h₀ {x : M} (hx : Code G A (s + 1) x none) :
        (x ∉ A ∧ ∀ y ∈ A, ¬ G.Adj y x) ∧ Strong G s (insert x A) := by
      have hxA : x ∉ A := fun hxA => hx x hxA 0 (Nat.zero_le _) A .zero
      have := h.free (hA.mono (by omega)) (fun z hz => hKA ((hK z).2 hz)) hsD hxA hx
      exact ⟨⟨hxA, this.1⟩, this.2⟩
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h₀ hx
    obtain ⟨⟨h₄, h₅⟩, h₆⟩ := h₀ hx'
    refine ⟨insert (x, x') A.diag, Finset.subset_insert _ _, Finset.mem_insert_self _ _,
      hS.insert (by rwa [hfst]) (by rwa [hsnd]) (fun p hp => ?_) (by rwa [hfst]) (by rwa [hsnd]),
      hcard ▸ (Finset.card_insert_le _ _).trans (by omega)⟩
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_diag.1 hp
    exact iff_of_false (h₂ _ hp₁) (h₅ _ (hp₂ ▸ hp₁))
  · -- Both vertices are reached from `y` by a path of length `t`.
    obtain ⟨hy, ht, C, hC⟩ := hx
    obtain ⟨-, -, C', hC'⟩ := hx'
    obtain ⟨S, h₁, h₂, h₃, -, -, h₄⟩ := Good.follow₂ (x := x) (x' := x') (C := C) (C' := C')
      (Finset.mem_diag.2 ⟨hy, rfl⟩) t (by rwa [hfst]) (by rwa [hsnd]) s (hS.mono (by omega))
    exact ⟨S, h₁, h₂, h₃, by omega⟩

/-- **A place of a vertex over a strong set `A` decides all formulas of quantifier rank at most `k`
with parameters in `A`**: two vertices with a common place satisfy the same formulas. The set `A`
has to contain the set `K` of all vertices of index less than `D`, and the number `D` must be large
enough compared with the number of the other elements of `A`. -/
theorem mem_unarySet_iff_of_code [Language.graph.Structure M] (h : IsFamily G idx)
    (hK : ∀ x, x ∈ K ↔ idx x < D)
    (hG : ∀ xs : Fin 2 → M, Structure.RelMap adj xs ↔ G.Adj (xs 0) (xs 1)) (hKA : K ⊆ A)
    (hA : Strong G (2 ^ (k + 1) - 1) A) (hc : A.card + (2 ^ (k + 1) - 1) ≤ K.card + D)
    {o : Option (M × ℕ)} (hx : Code G A (2 ^ k) x o) (hx' : Code G A (2 ^ k) x' o) {m : ℕ}
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin m)) (hφ : BoundedFormula.foRank φ ≤ k) {b : Fin m → M}
    (hb : ∀ i, b i ∈ A) : x ∈ φ.unarySet b ↔ x' ∈ φ.unarySet b := by
  have h2 : 2 ^ k = 2 ^ k - 1 + 1 := (Nat.sub_add_cancel (Nat.two_pow_pos k)).symm
  have hKA' := Finset.card_le_card hKA
  rw [h2] at hx hx'
  obtain ⟨S, h₁, h₂, h₃, h₄⟩ :=
    exists_good_of_code h hK hKA (hA.mono (by omega)) (by omega) hx hx'
  refine Good.realize_iff h hK hG φ hφ h₃ (by omega) ?_ fun i => i.elim0
  rintro (i | i)
  · simpa [Subsingleton.elim i 0] using h₂
  · exact h₁ (Finset.mem_diag.2 ⟨hb i, rfl⟩)

/-! ### Large patterns do not exist -/

/-- Let `a` be a matrix such that no element occurs in two different rows, and let `K` be a finite
set. At most `|K|` rows contain an element of `K`. So we can choose `n` rows without elements of `K`
if there are at least `n + |K|` rows. -/
theorem exists_rows {ι κ : Type*} [Fintype ι] {a : ι → κ → M}
    (ha : ∀ i j i' j', a i j = a i' j' → i = i') {n : ℕ} (hn : n + K.card ≤ Fintype.card ι) :
    ∃ I : Finset ι, I.card = n ∧ ∀ i ∈ I, ∀ j, a i j ∉ K := by
  have h₁ : (Finset.univ.filter fun i => ∃ j, a i j ∈ K).card ≤ K.card := by
    refine Finset.card_le_card_of_forall_subsingleton (fun i x => ∃ j, a i j = x)
      (fun i hi => ?_) ?_
    · obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
      exact ⟨_, hj, j, rfl⟩
    · rintro x - i ⟨-, j, hj⟩ i' ⟨-, j', hj'⟩
      exact ha i j i' j' (hj.trans hj'.symm)
  obtain ⟨I, hI, hIn⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ.filter fun i => ∃ j, a i j ∈ K)ᶜ) (n := n) (by
      rw [Finset.card_compl]
      omega)
  exact ⟨I, hIn, fun i hi j hj =>
    Finset.mem_compl.1 (hI hi) (Finset.mem_filter.2 ⟨Finset.mem_univ i, j, hj⟩)⟩

/-- If every row has `m` parameters, then the parameters of the rows in a finite set `I` lie in a
finite set with at most `|I| * m` elements. -/
theorem exists_params {ι : Type*} {m : ℕ} (b : ι → Fin m → M) (I : Finset ι) :
    ∃ B : Finset M, (∀ i ∈ I, ∀ u, b i u ∈ B) ∧ B.card ≤ I.card * m :=
  ⟨I.biUnion fun i => Finset.univ.image (b i), fun i hi u =>
    Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩,
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      Finset.card_image_le.trans_eq (Finset.card_fin m)⟩

/-- **There are no large patterns of two formulas.** Let `M` be the structure given by a graph with
the properties `P0050.IsFamily`. For two formulas `φ(x; y)` and `ψ(x; z)` in a single variable `x`
there is a number `N` such that `M` contains no pattern of `φ` and `ψ` with `N` rows and `N`
columns. -/
theorem IsFamily.exists_not_hasGrid {M : Type*} [Language.graph.Structure M] {G : SimpleGraph M}
    {idx : M → ℕ} (h : IsFamily G idx)
    (hG : ∀ xs : Fin 2 → M, Structure.RelMap adj xs ↔ G.Adj (xs 0) (xs 1)) {m₀ m₁ : ℕ}
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin m₀)) (ψ : Language.graph.Formula (Fin 1 ⊕ Fin m₁)) :
    ∃ N, ¬ HasGrid M φ ψ N := by
  obtain ⟨k, hφ, hψ⟩ : ∃ k, BoundedFormula.foRank φ ≤ k ∧ BoundedFormula.foRank ψ ≤ k :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  -- The strength `r` that is needed for formulas of rank `k`, the number `n` of rows and columns
  -- that lead to a contradiction, and the bound `D` for the indices that are treated separately.
  obtain ⟨r, hr⟩ : ∃ r, r = 2 ^ (k + 1) - 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (2 * r + 1) * (m₀ + m₁) * (2 ^ k + 1) + 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (2 * r + 1) * (n * (m₀ + m₁)) + r := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := h.exists_finset_idx_lt D
  refine ⟨n + K.card, ?_⟩
  rintro ⟨b, c, a, H⟩
  have hb (i j) : a i j ∈ φ.unarySet (b i) := ((H i j).1 i).2 rfl
  have hc (i j) : a i j ∈ ψ.unarySet (c j) := ((H i j).2 j).2 rfl
  -- We choose `n` rows without vertices of index less than `D`, and any `n` columns.
  obtain ⟨I, hI, hIK⟩ := exists_rows (K := K) (a := a) (n := n)
    (fun i j i' j' hii' => ((H i' j').1 i).1 (hii' ▸ hb i j)) (Fintype.card_fin _).ge
  obtain ⟨J, -, hJ⟩ : ∃ J ⊆ (Finset.univ : Finset (Fin (n + K.card))), J.card = n :=
    Finset.exists_subset_card_eq (by simp)
  -- The parameters of these rows and columns lie in a strong set `A` whose size is linear in `n`,
  -- apart from the elements of `K`.
  obtain ⟨B₀, hB₀, hBc₀⟩ := exists_params b I
  obtain ⟨B₁, hB₁, hBc₁⟩ := exists_params c J
  have hB : (B₀ ∪ B₁).card ≤ n * (m₀ + m₁) := by
    rw [hI] at hBc₀
    rw [hJ] at hBc₁
    rw [Nat.mul_add]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hBc₀ hBc₁)
  obtain ⟨A, hKA, hBA, hA, hAc⟩ := h.exists_strong hK r (n * (m₀ + m₁)) (B₀ ∪ B₁)
    ((Finset.card_le_card Finset.sdiff_subset).trans hB) hD.ge
  have hbA (i) (hi : i ∈ I) (u) : b i u ∈ A := hBA (Finset.mem_union_left _ (hB₀ i hi u))
  have hcA (j) (hj : j ∈ J) (u) : c j u ∈ A := hBA (Finset.mem_union_right _ (hB₁ j hj u))
  have hcard : A.card + r ≤ K.card + D := by
    have := Finset.card_sdiff_add_card_eq_card hKA
    omega
  rw [hr] at hA hcard
  -- The elements of the pattern in these rows and columns have different places over `A`.
  choose! o ho ho' using fun (p : Fin (n + K.card) × Fin (n + K.card)) (hp : p ∈ I ×ˢ J) =>
    h.exists_code hK A (2 ^ k) (hIK p.1 (Finset.mem_product.1 hp).1 p.2)
  have hinj := Finset.card_le_card_of_injOn o ho fun p hp p' hp' hoo => by
    obtain ⟨hpI, hpJ⟩ := Finset.mem_product.1 hp
    have h₁ := ho' p hp
    have h₂ : Code G A (2 ^ k) (a p'.1 p'.2) (o p) := by
      rw [hoo]
      exact ho' p' hp'
    have h₃ : a p'.1 p'.2 ∈ φ.unarySet (b p.1) :=
      (mem_unarySet_iff_of_code h hK hG hKA hA hcard h₁ h₂ φ hφ (hbA _ hpI)).1 (hb _ _)
    have h₄ : a p'.1 p'.2 ∈ ψ.unarySet (c p.2) :=
      (mem_unarySet_iff_of_code h hK hG hKA hA hcard h₁ h₂ ψ hψ (hcA _ hpJ)).1 (hc _ _)
    exact Prod.ext (((H _ _).1 _).1 h₃) (((H _ _).2 _).1 h₄)
  -- So `n ^ 2` is at most a constant times `n`, which contradicts the choice of `n`.
  rw [Finset.card_product, hI, hJ, Finset.card_insertNone, Finset.card_product,
    Finset.card_range] at hinj
  have h₁ : (A \ K).card * (2 ^ k + 1) ≤ (2 * r + 1) * (n * (m₀ + m₁)) * (2 ^ k + 1) :=
    Nat.mul_le_mul_right _ hAc
  have h₂ : n * n = (2 * r + 1) * (n * (m₀ + m₁)) * (2 ^ k + 1) + 2 * n := by
    calc n * n = n * ((2 * r + 1) * (m₀ + m₁) * (2 ^ k + 1) + 2) := by rw [← hn]
      _ = _ := by ring
  omega

end P0050
