module

public import Formalized.P0153.Linked
public import Formalized.P0153.Uniform
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-!
# P0153: parameters rarely occur together in codes

Let every element `b` of a finite set `B` have a code `f b`, which is a `d`-tuple of elements of a
finite set `A`, such that different elements have different codes. Two elements of `A` occur
*together* (`P0153.Together`) if they are entries of the same code. This file contains two facts.

* If every nonempty subset `S` of `A` has an element that occurs together with at most `r` other
  elements of `S`, then `B` has at most `#A * (r + 1) ^ d + 1` elements
  (`P0153.card_le_of_sparse`). To see this, remove such an element from `A` and use induction.
* Let the codes be given by a uniform property in the structures of a monadically dependent class,
  and let `A` have at most `n` elements. If `n` is large, then the condition is true for
  `r = n ^ δ` (`P0153.exists_sparse`).

For the second fact, suppose that every element of a set `S` occurs together with more than `n ^ δ`
other elements of `S`. Then there are `j` and `j'` such that the graph of all pairs of the entries
`j` and `j'` of the codes has at least `#S ^ (1 + δ / 2)` edges in `S`. By `P0153.exists_linked`, a
part of the edges of this graph codes an arbitrary finite graph `F` by walks of bounded length. This
part is given by a subset of `B`. So one formula defines all finite graphs `F` in the structures of
the class, if we use colours for `A`, for this subset of `B` and for some other sets. This is
impossible in a monadically dependent class.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace P0153

/-! ### Counting tuples -/

section Counting

variable {α β : Type*} {d r : ℕ}

/-- `x` and `y` are entries of the same tuple `f b` for some `b ∈ B`. -/
def Together (B : Finset β) (f : β → Fin d → α) (x y : α) : Prop :=
  ∃ b ∈ B, (∃ j, f b j = x) ∧ ∃ j, f b j = y

open Classical in
/-- Let the tuples `f b` for `b ∈ B` be different. If every nonempty subset `S` of `A` has an
element `x` that occurs in these tuples together with at most `r` other elements of `S`, then for
every `S ⊆ A` there are at most `#S * (r + 1) ^ d + 1` tuples with all entries in `S`. -/
theorem card_le_of_sparse (B : Finset β) (f : β → Fin d → α) (hf : Set.InjOn f B) (A : Finset α)
    (h : ∀ S ⊆ A, S.Nonempty → ∃ x ∈ S, (S.filter fun y => y ≠ x ∧ Together B f x y).card ≤ r) :
    ∀ S ⊆ A, (B.filter fun b => ∀ j, f b j ∈ S).card ≤ S.card * (r + 1) ^ d + 1 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hSA
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [Finset.card_empty, zero_mul, zero_add, Finset.card_le_one]
      intro b hb b' hb'
      rw [Finset.mem_filter] at hb hb'
      exact hf hb.1 hb'.1 (funext fun j => absurd (hb.2 j) (Finset.notMem_empty _))
    · obtain ⟨x, hx, hr⟩ := h S hSA hS
      set T := S.filter fun y => y ≠ x ∧ Together B f x y with hT
      have hsub : (B.filter fun b => ∀ j, f b j ∈ S) ⊆
          (B.filter fun b => ∀ j, f b j ∈ S.erase x) ∪
            (B.filter fun b => ∀ j, f b j ∈ insert x T) := by
        intro b hb
        rw [Finset.mem_filter] at hb
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hxb : ∃ j, f b j = x
        · refine Or.inr ⟨hb.1, fun j => ?_⟩
          rw [Finset.mem_insert, hT, Finset.mem_filter]
          by_cases hj : f b j = x
          · exact Or.inl hj
          · exact Or.inr ⟨hb.2 j, hj, b, hb.1, hxb, j, rfl⟩
        · exact Or.inl ⟨hb.1, fun j => Finset.mem_erase.2 ⟨fun hj => hxb ⟨j, hj⟩, hb.2 j⟩⟩
      have h1 := ih (S.erase x) (Finset.erase_ssubset hx) ((Finset.erase_subset _ _).trans hSA)
      have h2 : (B.filter fun b => ∀ j, f b j ∈ insert x T).card ≤ (r + 1) ^ d := by
        calc (B.filter fun b => ∀ j, f b j ∈ insert x T).card
            ≤ (Fintype.piFinset fun _ : Fin d => insert x T).card := by
              refine Finset.card_le_card_of_injOn f (fun b hb => ?_) (hf.mono fun b hb => ?_)
              · exact Fintype.mem_piFinset.2 (Finset.mem_filter.1 hb).2
              · exact (Finset.mem_filter.1 hb).1
          _ = (insert x T).card ^ d := by simp
          _ ≤ (r + 1) ^ d :=
              Nat.pow_le_pow_left ((Finset.card_insert_le _ _).trans (by omega)) d
      have h3 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
      calc (B.filter fun b => ∀ j, f b j ∈ S).card
          ≤ _ := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ (S.erase x).card * (r + 1) ^ d + 1 + (r + 1) ^ d := Nat.add_le_add h1 h2
        _ = S.card * (r + 1) ^ d + 1 := by rw [← h3]; ring

/-- The graph in which two different elements `u` and `v` are adjacent if they are the entries `j`
and `j'` of one of the tuples `f b` with `b ∈ B`, in one of the two orders. -/
def entryGraph (B : Finset β) (f : β → Fin d → α) (j j' : Fin d) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∃ b ∈ B, (f b j = u ∧ f b j' = v) ∨ (f b j = v ∧ f b j' = u)
  symm := ⟨fun _ _ ⟨h, b, hb, h'⟩ => ⟨h.symm, b, hb, h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- If every element of `S` occurs in the tuples `f b` together with more than `r` other elements
of `S`, then one of the graphs `entryGraph B f j j'` has many edges in `S`. -/
theorem exists_edges_ge (B : Finset β) (f : β → Fin d → α) (S : Finset α) (hS : S.Nonempty)
    (h : ∀ x ∈ S, r < (S.filter fun y => y ≠ x ∧ Together B f x y).card) :
    ∃ j j', S.card * r ≤ d ^ 2 * edges (entryGraph B f j j') S := by
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.1 ((Nat.zero_le r).trans_lt (h x₀ hx₀))
  obtain ⟨-, -, b₀, -, ⟨j₀, -⟩, -⟩ := Finset.mem_filter.1 hy₀
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d × Fin d))
    (fun p => edges (entryGraph B f p.1 p.2) S) ⟨(j₀, j₀), Finset.mem_univ _⟩
  refine ⟨p.1, p.2, ?_⟩
  have h1 : S.card * r ≤ ((S ×ˢ S).filter fun q => q.2 ≠ q.1 ∧ Together B f q.1 q.2).card := by
    rw [Finset.card_filter, Finset.sum_product, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
    rw [← Finset.card_filter]
    exact (h x hx).le
  have h2 : ((S ×ˢ S).filter fun q => q.2 ≠ q.1 ∧ Together B f q.1 q.2) ⊆
      Finset.univ.biUnion fun p : Fin d × Fin d =>
        (S ×ˢ S).filter fun q => (entryGraph B f p.1 p.2).Adj q.1 q.2 := by
    intro q hq
    obtain ⟨hq, hne, b, hb, ⟨j, hj⟩, j', hj'⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_biUnion.2 ⟨(j, j'), Finset.mem_univ _,
      Finset.mem_filter.2 ⟨hq, hne.symm, b, hb, Or.inl ⟨hj, hj'⟩⟩⟩
  calc S.card * r ≤ _ := h1
    _ ≤ _ := Finset.card_le_card h2
    _ ≤ (Finset.univ : Finset (Fin d × Fin d)).card * edges (entryGraph B f p.1 p.2) S := by
        refine Finset.card_biUnion_le_card_mul _ _ _ fun q hq => ?_
        have := hp q hq
        simpa only [edges_eq] using this
    _ = d ^ 2 * edges (entryGraph B f p.1 p.2) S := by simp [sq]

end Counting

/-! ### The property that is defined with colours -/

section Definability

variable {L : Language.{u, v}} {κ : Type} {d : ℕ}

/-- The composition of a tuple `x` with a pair of indices is the pair of the values of `x`. -/
theorem comp_vec_two {ι M : Type*} (x : ι → M) (a b : ι) : x ∘ ![a, b] = ![x a, x b] := by
  ext i
  fin_cases i <;> rfl

/-- `Linked` with a tuple instead of an infinite sequence. -/
theorem linked_iff_fin {V : Type*} {R : Set V} {E : V → V → Prop} {ℓ : ℕ} {x y : V} :
    Linked R E ℓ x y ↔ ∃ z : Fin (ℓ + 1) → V, z 0 = x ∧ z (Fin.last ℓ) = y ∧
      (∀ t : Fin ℓ, z t.castSucc = z t.succ ∨ E (z t.castSucc) (z t.succ)) ∧
      ∀ t, z t ∈ R → z t = x ∨ z t = y := by
  constructor
  · rintro ⟨z, h0, h1, h2, h3⟩
    exact ⟨fun t => z t, h0, h1, fun t => h2 t t.2, fun t => h3 t (Nat.le_of_lt_succ t.2)⟩
  · rintro ⟨z, h0, h1, h2, h3⟩
    refine ⟨fun t => z (Fin.ofNat (ℓ + 1) t), h0, ?_, fun t ht => ?_, fun t _ => h3 _⟩
    · have : Fin.ofNat (ℓ + 1) ℓ = Fin.last ℓ := Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_self ℓ))
      simpa only [this] using h1
    · have e1 : Fin.ofNat (ℓ + 1) t = (⟨t, ht⟩ : Fin ℓ).castSucc :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have e2 : Fin.ofNat (ℓ + 1) (t + 1) = (⟨t, ht⟩ : Fin ℓ).succ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      simpa only [e1, e2] using h2 ⟨t, ht⟩

/-- If the steps are given by a uniform property and `R` is a colour, then `Linked` is uniform. -/
theorem Uniform.linked {P : Rel.{u, v, w} L κ (Fin 2)} (hP : Uniform P) (c : κ) (ℓ : ℕ) :
    Uniform fun (M : Type w) [L.Structure M] (σ : κ → Set M) (x : Fin 2 → M) =>
      Linked (σ c) (fun a b => P M σ ![a, b]) ℓ (x 0) (x 1) := by
  have key : Uniform fun (M : Type w) [L.Structure M] (σ : κ → Set M)
      (y : Fin 2 ⊕ Fin (ℓ + 1) → M) =>
      y (.inr 0) = y (.inl 0) ∧ y (.inr (Fin.last ℓ)) = y (.inl 1) ∧
      (∀ t : Fin ℓ, y (.inr t.castSucc) = y (.inr t.succ) ∨
        P M σ (y ∘ ![.inr t.castSucc, .inr t.succ])) ∧
      ∀ t : Fin (ℓ + 1), y (.inr t) ∈ σ c → y (.inr t) = y (.inl 0) ∨ y (.inr t) = y (.inl 1) :=
    (Uniform.eq _ _).and <| (Uniform.eq _ _).and <|
      (Uniform.forall_finite fun t => (Uniform.eq _ _).or (hP.relabel _)).and <|
      Uniform.forall_finite fun t =>
        (Uniform.colour _ _).imp ((Uniform.eq _ _).or (Uniform.eq _ _))
  refine key.exists_tuple.congr fun M _ σ x => ?_
  simp only [linked_iff_fin, comp_vec_two, Sum.elim_inr, Sum.elim_inl]

/-- The colours that are used in the proof: sets `U j` for `j : Fin d`, the set `A` of parameters,
the set `R` of the elements that represent the vertices of a graph, and a set `Q` of elements with
codes. -/
abbrev Colours (d : ℕ) := Fin d ⊕ Fin 3

/-- `u` is the entry `j` of a code `z` of `b` such that `z t` belongs to `A` and to `U t` for all
`t`. -/
def Entry (E : Rel.{u, v, w} L Unit (Fin 1 ⊕ Fin d)) (j : Fin d) (M : Type w) [L.Structure M]
    (σ : Colours d → Set M) (b u : M) : Prop :=
  ∃ z : Fin d → M, (∀ t, z t ∈ σ (.inr 0) ∧ z t ∈ σ (.inl t)) ∧
    E M (fun _ => σ (.inr 0)) (Sum.elim ![b] z) ∧ z j = u

/-- If `E` is uniform, then `Entry` is a uniform property of `b` and `u`. -/
theorem Uniform.entry {E : Rel.{u, v, w} L Unit (Fin 1 ⊕ Fin d)} (hE : Uniform E) (j : Fin d) :
    Uniform fun (M : Type w) [L.Structure M] (σ : Colours d → Set M) (x : Fin 2 → M) =>
      Entry E j M σ (x 0) (x 1) := by
  have key : Uniform fun (M : Type w) [L.Structure M] (σ : Colours d → Set M)
      (y : Fin 2 ⊕ Fin d → M) =>
      (∀ t : Fin d, y (.inr t) ∈ σ (.inr 0) ∧ y (.inr t) ∈ σ (.inl t)) ∧
      E M (σ ∘ fun _ => .inr 0) (y ∘ Sum.elim (fun _ => .inl 0) .inr) ∧
      y (.inr j) = y (.inl 1) :=
    (Uniform.forall_finite fun t => (Uniform.colour _ _).and (Uniform.colour _ _)).and <|
      ((hE.recolour _).relabel _).and (Uniform.eq _ _)
  refine key.exists_tuple.congr fun M _ σ x => exists_congr fun z => ?_
  have : Sum.elim x z ∘ Sum.elim (fun _ => .inl 0) .inr = (Sum.elim ![x 0] z : Fin 1 ⊕ Fin d → M) :=
    funext fun
      | .inl t => by rw [Subsingleton.elim t 0]; rfl
      | .inr t => rfl
  rw [this]
  rfl

/-- `x 0` and `x 1` are the entries `j` and `j'`, in one of the two orders, of codes of the same
element of `Q`. -/
def Step (E : Rel.{u, v, w} L Unit (Fin 1 ⊕ Fin d)) (j j' : Fin d) (M : Type w) [L.Structure M]
    (σ : Colours d → Set M) (x : Fin 2 → M) : Prop :=
  ∃ b, b ∈ σ (.inr 2) ∧ ((Entry E j M σ b (x 0) ∧ Entry E j' M σ b (x 1)) ∨
    (Entry E j M σ b (x 1) ∧ Entry E j' M σ b (x 0)))

/-- If `E` is uniform, then `Step` is uniform. -/
theorem Uniform.step {E : Rel.{u, v, w} L Unit (Fin 1 ⊕ Fin d)} (hE : Uniform E) (j j' : Fin d) :
    Uniform (Step E j j') := by
  have h (j : Fin d) (i : Fin 2) : Uniform fun (M : Type w) [L.Structure M]
      (σ : Colours d → Set M) (y : Fin 2 ⊕ Unit → M) =>
      Entry E j M σ (y (.inr ())) (y (.inl i)) :=
    (hE.entry j).relabel ![Sum.inr (), Sum.inl i]
  exact Uniform.exists_elem <| (Uniform.colour (.inr 2) (.inr ())).and <|
    ((h j 0).and (h j' 1)).or ((h j 1).and (h j' 0))

end Definability

/-! ### Monadically dependent classes -/

variable {L : Language.{u, v}} {d : ℕ} {C : Set (CategoryTheory.Bundled.{w} L.Structure)}

open Classical in
/-- Let `C` be monadically dependent, let `E i` be finitely many uniform properties, let `δ > 0`,
and let `n` be large. In `M ∈ C` let `A` be a set with at most `n` elements, and let every `b ∈ B`
have exactly one code `f b` for the property `E i` with entries in `A` and in the sets `U t`. Then
every nonempty subset `S` of `A` has an element that occurs in these codes together with at most
`n ^ δ` other elements of `S`. -/
theorem exists_sparse (hC : MonadicallyDependent C) {I : Type} [Finite I]
    {E : I → Rel.{u, v, w} L Unit (Fin 1 ⊕ Fin d)} (hE : ∀ i, Uniform (E i)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → ∀ M ∈ C, ∀ A : Finset M, A.card ≤ n →
      ∀ (i : I) (U : Fin d → Set M) (B : Finset M) (f : M → Fin d → M),
      (∀ b ∈ B, ∀ z : Fin d → M, (∀ t, z t ∈ (A : Set M) ∧ z t ∈ U t) ∧
        E i M (fun _ => (A : Set M)) (Sum.elim ![b] z) ↔ z = f b) →
      ∀ S ⊆ A, S.Nonempty →
        ∃ x ∈ S, (S.filter fun y => y ≠ x ∧ Together B f x y).card ≤ ⌈(n : ℝ) ^ δ⌉₊ := by
  obtain ⟨ℓ, hℓ⟩ := exists_linked.{w} (δ / 2) (half_pos hδ)
  choose N hN using hℓ
  -- For all `i`, `j` and `j'` there is a graph `F` that the walks in the graph of the pairs of
  -- entries `j` and `j'` never define. It has `m` vertices.
  have hθ (τ : I × Fin d × Fin d) :=
    hC.exists_graph (((hE τ.1).step τ.2.1 τ.2.2).linked (.inr 1) ℓ)
  choose m F hF using hθ
  obtain ⟨N₂, hN₂⟩ := (Set.finite_range fun τ => N (m τ)).bddAbove
  have h1 := ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (N₂ : ℝ)
  have h2 := ((tendsto_rpow_atTop (half_pos hδ)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop ((d : ℝ) ^ 2)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (h1.and h2)
  refine ⟨N₁, fun n hn M hM A hA i U B f hf S hSA hS => ?_⟩
  obtain ⟨hn1, hn2⟩ := hN₁ n hn
  simp only [Function.comp_apply] at hn1 hn2
  by_contra! hcon
  -- One of the graphs of pairs of entries has many edges in `S`.
  obtain ⟨j, j', hjj⟩ := exists_edges_ge B f S hS hcon
  have hr : (n : ℝ) ^ δ ≤ ⌈(n : ℝ) ^ δ⌉₊ := Nat.le_ceil _
  have hrS : ⌈(n : ℝ) ^ δ⌉₊ < S.card := by
    obtain ⟨x, hx⟩ := hS
    exact (hcon x hx).trans_le (Finset.card_filter_le _ _)
  have hSn : S.card ≤ n := (Finset.card_le_card hSA).trans hA
  have hNS : N (m (i, j, j')) ≤ S.card := by
    refine (hN₂ ⟨(i, j, j'), rfl⟩).trans ?_
    have : (N₂ : ℝ) ≤ S.card := hn1.trans (hr.trans (by exact_mod_cast hrS.le))
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt (hrS.trans_le hSn)
  have hd : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : 0 < d := j.pos
    positivity
  have hdense : (S.card : ℝ) ^ (1 + δ / 2) ≤ edges (entryGraph B f j j') S := by
    have hpow : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ δ := by
      rw [← Real.rpow_add hn0, add_halves]
    calc (S.card : ℝ) ^ (1 + δ / 2) = S.card * (S.card : ℝ) ^ (δ / 2) :=
          Real.rpow_one_add' (Nat.cast_nonneg _) (by positivity)
      _ ≤ S.card * (n : ℝ) ^ (δ / 2) := by gcongr
      _ ≤ edges (entryGraph B f j j') S := by
          refine le_of_mul_le_mul_left ?_ hd
          calc (d : ℝ) ^ 2 * (S.card * (n : ℝ) ^ (δ / 2))
              ≤ (n : ℝ) ^ (δ / 2) * (S.card * (n : ℝ) ^ (δ / 2)) := by gcongr
            _ = S.card * (n : ℝ) ^ δ := by rw [← hpow]; ring
            _ ≤ S.card * ⌈(n : ℝ) ^ δ⌉₊ := by gcongr
            _ ≤ (d : ℝ) ^ 2 * edges (entryGraph B f j j') S := by exact_mod_cast hjj
  -- A part `E₀` of the edges codes the graph `F`. We keep the elements of `B` for these edges.
  obtain ⟨φ, E₀, hE₀, hsymm, hlink⟩ := hN (m (i, j, j')) (entryGraph B f j j') S hNS hdense
    (F (i, j, j'))
  let σ : Colours d → Set M :=
    Sum.elim U ![(A : Set M), Set.range φ, {b | b ∈ B ∧ E₀ (f b j) (f b j')}]
  have hentry : ∀ b ∈ B, ∀ t u, Entry (E i) t M σ b u ↔ f b t = u := by
    intro b hb t u
    constructor
    · rintro ⟨z, hz, hEz, rfl⟩
      rw [(hf b hb z).1 ⟨hz, hEz⟩]
    · rintro rfl
      exact ⟨f b, ((hf b hb _).2 rfl).1, ((hf b hb _).2 rfl).2, rfl⟩
  have hstep : (fun a b => Step (E i) j j' M σ ![a, b]) = E₀ := by
    funext a b
    refine propext ⟨?_, fun h => ?_⟩
    · rintro ⟨e, ⟨he, he'⟩, h | h⟩
      · have h1 := (hentry e he j a).1 h.1
        have h2 := (hentry e he j' b).1 h.2
        rwa [h1, h2] at he'
      · have h1 := (hentry e he j b).1 h.1
        have h2 := (hentry e he j' a).1 h.2
        rw [h1, h2] at he'
        exact hsymm _ _ he'
    · obtain ⟨-, e, he, h' | h'⟩ := (hE₀ a b h).1
      · refine ⟨e, ⟨he, by rwa [h'.1, h'.2]⟩, Or.inl ⟨?_, ?_⟩⟩
        · exact (hentry e he j a).2 h'.1
        · exact (hentry e he j' b).2 h'.2
      · refine ⟨e, ⟨he, by rw [h'.1, h'.2]; exact hsymm _ _ h⟩, Or.inr ⟨?_, ?_⟩⟩
        · exact (hentry e he j b).2 h'.1
        · exact (hentry e he j' a).2 h'.2
  refine hF (i, j, j') M hM σ φ fun a b hab => ?_
  simp only [hstep]
  exact ⟨fun h => Or.inl ((hlink a b hab).1 h), fun h =>
    h.elim (hlink a b hab).2 fun h => ((hlink b a hab.symm).2 h).symm⟩

end P0153
