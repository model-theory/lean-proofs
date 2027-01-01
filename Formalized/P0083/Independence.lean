module

public import Formalized.P0083.Limit

/-!
# P0083: the independence relation

We define the independence relation `P0083.indep Λ` on the models of cardinality `|Λ|` in the class
`P0083.aec Λ`, and prove its properties except uniqueness, which has its own file.

Let `B ≤ M` be strong substructures of `N`. A row `x` of `N` is *independent* from `M` over `B`
(`P0083.RowInd`) if `x ∈ M` implies `x ∈ B`, and if, for `x ∉ M`, all marks of `M` that `x` selects
are in `B`. An element `c` is independent from `M` over `B` (`P0083.Indep`) if the following holds.

1. If the mark of `c` is in `M`, then it is in `B`.
2. The row of `c`, if there is one, is independent from `M` over `B`.
3. If `c` is a column and `t ∈ B` is a column with the same mark and the same index, then `c ∈ M`
   implies `c ∈ B`, and the finitely many rows at which `c` and `t` differ are independent from `M`
   over `B`.

Main results:

* `P0083.indep`: this is an independence relation (invariance, monotonicity, base monotonicity).
* `P0083.extension`, `P0083.universalContinuity`: extension and universal continuity.
* `P0083.localCharacter`: `θ`-local character for every regular `θ` that is greater than the number
  of kinds. The independence of `c` is controlled by less than `θ` elements, because a row selects
  at most one mark of each kind.
-/

@[expose] public noncomputable section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal
open scoped symmDiff

variable {Λ : Type u} [HasKinds Λ] [DecidableEq Λ]

section
variable {N : Type u} [(Lang Λ).Structure N]

/-- The condition on a row `x` that is attached to an element: if `x` is in `M`, then it is in `B`;
if `x` is not in `M`, then all marks of `M` that it selects are in `B`. -/
def RowInd (B M : (Lang Λ).Substructure N) (x : N) : Prop :=
  (x ∈ M → x ∈ B) ∧ (x ∉ M → ∀ a ∈ M, ∀ ν, Is Λ (.mark ν) a → Sel M x a → a ∈ B)

/-- `c ⫝^N_B M`. The three conditions concern the mark of `c`, the row of `c`, and, if `c` is a
column with mark in `B`, the column `c` itself and the rows at which it differs from the columns
of `B`. -/
def Indep (B M : (Lang Λ).Substructure N) (c : N) : Prop :=
  (∀ ν, Is Λ (.mark ν) (markOf Λ c) → markOf Λ c ∈ M → markOf Λ c ∈ B) ∧
  (Is Λ .row (rowOf Λ c) → RowInd B M (rowOf Λ c)) ∧
  ∀ t ∈ B, ∀ a u, IsCol Λ c a u → IsCol Λ t a u →
    (c ∈ M → c ∈ B) ∧ ∀ x ∈ dif Λ c t, RowInd B M x

variable {B B' M M' : (Lang Λ).Substructure N} {c x : N}

theorem Strong.frameOn_top (hB : Strong B) : FrameOn (⊤ : (Lang Λ).Substructure N) := hB.mem.1

omit [DecidableEq Λ] in
theorem RowInd.of_mem (hx : x ∈ B) (h : B ≤ M) : RowInd B M x :=
  ⟨fun _ => hx, fun h' => absurd (h hx) h'⟩

/-- The rows at which two columns differ are rows. -/
theorem is_row_of_mem_dif (hN : FrameOn (⊤ : (Lang Λ).Substructure N)) {i t : N}
    (h : x ∈ dif Λ i t) : Is Λ .row x := by
  obtain ⟨e, ⟨he, rfl, -⟩, -⟩ := h
  exact hN.rowOf_rd e (Substructure.mem_top _) he

/-- Independence of a row from `M` implies independence from every smaller `M'`. -/
theorem RowInd.mono [Infinite Λ] (hM : Strong M) (hM' : Strong M') (hBM' : B ≤ M') (h : M' ≤ M)
    (hx : Is Λ .row x) (h1 : RowInd B M x) : RowInd B M' x := by
  refine ⟨fun h2 => h1.1 (h h2), fun h2 a ha ν hν hs => ?_⟩
  have h3 : x ∉ M := fun h3 => h2 (hBM' (h1.1 h3))
  exact h1.2 h3 a (h ha) ν hν ((hM.sel_mono hM' h h3 hx ha hν).1 hs)

/-- Monotonicity. -/
theorem Indep.mono [Infinite Λ] (hM : Strong M) (hM' : Strong M') (hBM' : B ≤ M') (h : M' ≤ M)
    (h1 : Indep B M c) : Indep B M' c := by
  refine ⟨fun ν hν h2 => h1.1 ν hν (h h2), fun h2 => (h1.2.1 h2).mono hM hM' hBM' h h2,
    fun t ht a w hc ht' => ?_⟩
  obtain ⟨h2, h3⟩ := h1.2.2 t ht a w hc ht'
  exact ⟨fun h4 => h2 (h h4), fun x hx =>
    (h3 x hx).mono hM hM' hBM' h (is_row_of_mem_dif hM.frameOn_top hx)⟩

omit [DecidableEq Λ] in
/-- `d(i, t) ⊆ d(i, j) ∪ d(j, t)`. -/
theorem mem_dif_or {i j t a : N} {w : Λ} (hi : IsCol Λ i a w) (hj : IsCol Λ j a w)
    (h : x ∈ dif Λ i t) : x ∈ dif Λ i j ∨ x ∈ dif Λ j t := by
  obtain ⟨e, he, h⟩ := h
  rw [hi.2] at he
  by_cases h1 : Val Λ e i ↔ Val Λ e j
  · exact .inr ⟨e, by rwa [hj.2], fun h2 => h (h1.trans h2)⟩
  · exact .inl ⟨e, by rwa [hi.2], h1⟩

/-- Base monotonicity. -/
theorem Indep.base_mono [Infinite Λ] (hB : Strong B) (hB' : Strong B') (hB'M : B' ≤ M) (h : B ≤ B')
    (h1 : Indep B M c) : Indep B' M c := by
  have hrow {x : N} (h2 : RowInd B M x) : RowInd B' M x :=
    ⟨fun h3 => h (h2.1 h3), fun h3 a ha ν hν hs => h (h2.2 h3 a ha ν hν hs)⟩
  refine ⟨fun ν hν h2 => h (h1.1 ν hν h2), fun h2 => hrow (h1.2.1 h2), fun t ht a w hc ht' => ?_⟩
  -- the mark of `c` is in `B'`, hence in `M`, hence in `B`
  have ha : a ∈ B' := ht'.2 ▸ markOf_mem ht
  obtain ⟨ν, hν⟩ : ∃ ν, Is Λ (.mark ν) a := by
    have := hB.frameOn_top.markOf_col t (Substructure.mem_top _) w ht'.1
    rwa [ht'.2] at this
  have haB : a ∈ B := by
    have := h1.1 ν (by rwa [hc.2]) (by rw [hc.2]; exact hB'M ha)
    rwa [hc.2] at this
  obtain ⟨t₀, ht₀, ht₀'⟩ := hB.frame.exists_col a haB ν hν w
  obtain ⟨h2, h3⟩ := h1.2.2 t₀ ht₀ a w hc ht₀'
  refine ⟨fun h4 => h (h2 h4), fun x hx => ?_⟩
  rcases mem_dif_or hc ht₀' hx with h4 | h4
  · exact hrow (h3 x h4)
  · exact RowInd.of_mem (hB'.mem_of_mem_dif (h ht₀) ht ht₀' ht' h4) hB'M

/-! ### Invariance under embeddings -/

variable {N' : Type u} [(Lang Λ).Structure N']

omit [DecidableEq Λ] in
theorem apply_mem_map_iff (f : N ↪[Lang Λ] N') : f x ∈ M.map f.toHom ↔ x ∈ M := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact f.injective h ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

theorem rowInd_map_iff (f : N ↪[Lang Λ] N') (hf : Strong f.toHom.range) (hx : Is Λ .row x) :
    RowInd (B.map f.toHom) (M.map f.toHom) (f x) ↔ RowInd B M x := by
  unfold RowInd
  rw [apply_mem_map_iff, apply_mem_map_iff]
  refine and_congr_right fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h a ha ν hν hs
    exact (apply_mem_map_iff f).1 (h (f a) ((apply_mem_map_iff f).2 ha) ν ((is_map_iff f).2 hν)
      ((sel_map_iff f hf hx hν).2 hs))
  · rintro h _ ⟨a, ha, rfl⟩ ν hν hs
    have hν' : Is Λ (.mark ν) a := (is_map_iff f).1 hν
    exact (apply_mem_map_iff f).2 (h a ha ν hν' ((sel_map_iff f hf hx hν').1 hs))

/-- **Invariance.** Independence does not change under strong embeddings; in particular, it does
not depend on the big model. -/
theorem indep_map_iff [Infinite Λ] (f : N ↪[Lang Λ] N') (hf : Strong f.toHom.range)
    (hN : FrameOn (⊤ : (Lang Λ).Substructure N)) (c : N) :
    Indep (B.map f.toHom) (M.map f.toHom) (f c) ↔ Indep B M c := by
  unfold Indep
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [← map_markOf, is_map_iff, apply_mem_map_iff]
  · rw [← map_rowOf, is_map_iff]
    exact forall_congr' fun h => rowInd_map_iff f hf h
  · constructor
    · intro h t ht a w hc ht'
      obtain ⟨h1, h2⟩ := h (f t) ((apply_mem_map_iff f).2 ht) (f a) w ((isCol_map_iff f).2 hc)
        ((isCol_map_iff f).2 ht')
      rw [apply_mem_map_iff, apply_mem_map_iff] at h1
      refine ⟨h1, fun x hx => (rowInd_map_iff f hf (is_row_of_mem_dif hN hx)).1 (h2 _ ?_)⟩
      rw [dif_map f hf hc ht']
      exact ⟨x, hx, rfl⟩
    · rintro h _ ⟨t, ht, rfl⟩ a w hc ht'
      obtain rfl : f (markOf Λ c) = a := by rw [map_markOf]; exact hc.2
      have hc' : IsCol Λ c (markOf Λ c) w := (isCol_map_iff f).1 hc
      have ht'' : IsCol Λ t (markOf Λ c) w := (isCol_map_iff f).1 ht'
      obtain ⟨h1, h2⟩ := h t ht _ w hc' ht''
      rw [apply_mem_map_iff, apply_mem_map_iff]
      refine ⟨h1, fun y hy => ?_⟩
      have hy' : y ∈ f '' dif Λ c t := by rwa [← dif_map f hf hc' ht'']
      obtain ⟨x, hx, rfl⟩ := hy'
      exact (rowInd_map_iff f hf (is_row_of_mem_dif hN hx)).2 (h2 x hx)

end

/-- The independence relation of P0083. -/
def indep (Λ : Type u) [HasKinds Λ] [DecidableEq Λ] [Infinite Λ] :
    (aec Λ).IndependenceRelation #Λ where
  Indep := fun B M c => Indep B M c
  indep_map_iff := fun f _ _ c hf _ h => indep_map_iff f hf h.strong.frameOn_top c
  mono := fun h h' hM => Indep.mono h.strong h'.strong h'.le hM
  base_mono := fun h h' hB => Indep.base_mono h.strong_base h'.strong_base h'.le hB

/-! ### Continuity and local character -/

section
variable {N : Type u} [(Lang Λ).Structure N]

omit [DecidableEq Λ] in
/-- If a row selects a mark of a smaller structure with respect to the bigger one, then also with
respect to the smaller one. -/
theorem Sel.anti {S S' : (Lang Λ).Substructure N} {x a : N} (h : S ≤ S') (hs : Sel S' x a) :
    Sel S x a := by
  obtain ⟨e, he, h1, h2⟩ := hs
  exact ⟨e, he, h1, fun i hi => h2 i (h hi)⟩

/-- **Universal continuity.** Every condition in the definition of independence concerns only one
element of the union of the chain at a time. -/
theorem universalContinuity [Infinite Λ] : (indep Λ).UniversalContinuity := by
  intro θ hθ _ N S c hS h
  have h0 : θ.ord ≠ 0 := fun h0 => hθ.pos.ne' (Cardinal.ord_eq_zero.1 h0)
  have hmem {x : N} : x ∈ (⨆ α : Set.Iio θ.ord, S α) ↔ ∃ α < θ.ord, x ∈ S α :=
    AEC.mem_iSup_Iio h0 hS.mono
  -- the condition on a row passes to the union
  have hrow {x : N} (hx : ∀ α < θ.ord, RowInd (S 0) (S α) x) :
      RowInd (S 0) (⨆ α : Set.Iio θ.ord, S α) x := by
    refine ⟨fun h1 => ?_, fun h1 a ha ν hν hs => ?_⟩
    · obtain ⟨α, hα, h2⟩ := hmem.1 h1
      exact (hx α hα).1 h2
    · obtain ⟨α, hα, h2⟩ := hmem.1 ha
      exact (hx α hα).2 (fun h3 => h1 (hmem.2 ⟨α, hα, h3⟩)) a h2 ν hν
        (hs.anti fun y hy => hmem.2 ⟨α, hα, hy⟩)
  refine ⟨fun ν hν h1 => ?_, fun h1 => hrow fun α hα => (h α hα).2.1 h1,
    fun t ht a w hc ht' => ⟨fun h1 => ?_, fun x hx => hrow fun α hα =>
      ((h α hα).2.2 t ht a w hc ht').2 x hx⟩⟩
  · obtain ⟨α, hα, h2⟩ := hmem.1 h1
    exact (h α hα).1 ν hν h2
  · obtain ⟨α, hα, h2⟩ := hmem.1 h1
    exact ((h α hα).2.2 t ht a w hc ht').1 h2

omit [DecidableEq Λ] in
/-- Less than `θ` elements of the union of a chain of regular length `θ` lie in one member. -/
theorem exists_subset_of_mk_lt {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    {S : Ordinal.{u} → (Lang Λ).Substructure N} (mono : ∀ α β, α ≤ β → β < θ.ord → S α ≤ S β)
    {A : Set N} (hA : #A < θ) (hAS : ∀ y ∈ A, ∃ α < θ.ord, y ∈ S α) :
    ∃ α < θ.ord, A ⊆ S α := by
  choose f hf hfS using fun y : A => hAS y y.2
  have hlt : ⨆ y, f y < θ.ord := Ordinal.iSup_lt_of_lt_cof (by rwa [hθ.cof_ord]) hf
  exact ⟨_, hlt, fun y hy => mono _ _ (Ordinal.le_iSup f ⟨y, hy⟩) hlt (hfS ⟨y, hy⟩)⟩

/-- Suppose that there are less than `θ` kinds. For a row `x` the independence of `x` from `U` over
a smaller structure `B` is controlled by a subset of `U` of cardinality less than `θ`. -/
theorem exists_controls_rowInd {θ : Cardinal.{u}} (h0 : ℵ₀ ≤ θ) (h : #(Kind Λ) < θ)
    {U : (Lang Λ).Substructure N} (hU : Strong U) {x : N} (hx : Is Λ .row x) :
    ∃ Z : Set N, #Z < θ ∧ Z ⊆ U ∧ ∀ B : (Lang Λ).Substructure N, Z ⊆ B → RowInd B U x := by
  by_cases hxU : x ∈ U
  · exact ⟨{x}, by simpa using one_lt_aleph0.trans_le h0, by simpa using hxU, fun B hB =>
      ⟨fun _ => hB rfl, fun h => absurd hxU h⟩⟩
  · let Z : Set N := {a | a ∈ U ∧ ∃ ν, Is Λ (.mark ν) a ∧ Sel U x a}
    refine ⟨Z, ?_, fun a ha => ha.1, fun B hB => ⟨fun h => absurd h hxU, fun _ a ha ν hν hs =>
      hB ⟨ha, ν, hν, hs⟩⟩⟩
    -- the row selects at most one mark of each kind
    choose k hk using fun a : Z => a.2.2
    refine (mk_le_of_injective (f := k) fun a a' haa => Subtype.ext ?_).trans_lt h
    exact hU.sel x (Substructure.mem_top _) hxU hx (k a) a a.2.1 a' a'.2.1 (hk a).1
      (haa ▸ (hk a').1) (hk a).2 (hk a').2

/-- **Local character** for universal chains whose length is a regular cardinal greater than the
number of kinds. -/
theorem localCharacter [Infinite Λ] {θ : Cardinal.{u}} (hθ : θ.IsRegular) (h : #(Kind Λ) < θ) :
    (indep Λ).LocalCharacter θ := by
  intro N S c hS
  have h0 : θ.ord ≠ 0 := fun h0 => hθ.pos.ne' (Cardinal.ord_eq_zero.1 h0)
  have hmem {x : N} : x ∈ (⨆ α : Set.Iio θ.ord, S α) ↔ ∃ α < θ.ord, x ∈ S α :=
    AEC.mem_iSup_Iio h0 hS.mono
  have hU : Strong (⨆ α : Set.Iio θ.ord, S α) :=
    AEC.strong_iSup_Iio (K := aec Λ) h0 hS.mono hS.strong
  change ∃ α < θ.ord, Indep (S α) (⨆ α : Set.Iio θ.ord, S α) c
  generalize (⨆ α : Set.Iio θ.ord, S α) = U at hmem hU ⊢
  have hle {α} (hα : α < θ.ord) : S α ≤ U := fun y hy => hmem.2 ⟨α, hα, hy⟩
  have hN : FrameOn (⊤ : (Lang Λ).Substructure N) := hU.frameOn_top
  -- sets of cardinality less than `θ` that control the three conditions
  have hempty : #(∅ : Set N) < θ := by simpa using hθ.pos
  obtain ⟨Z₁, hZ₁, hZ₁U, h₁⟩ : ∃ Z : Set N, #Z < θ ∧ Z ⊆ U ∧
      ∀ B : (Lang Λ).Substructure N, Z ⊆ B → Is Λ .row (rowOf Λ c) → RowInd B U (rowOf Λ c) := by
    by_cases hr : Is Λ .row (rowOf Λ c)
    · obtain ⟨Z, h1, h2, h3⟩ := exists_controls_rowInd hθ.aleph0_le h hU hr
      exact ⟨Z, h1, h2, fun B hB _ => h3 B hB⟩
    · exact ⟨∅, hempty, Set.empty_subset _, fun _ _ hr' => absurd hr' hr⟩
  obtain ⟨Z₂, hZ₂, hZ₂U, h₂⟩ : ∃ Z : Set N, #Z < θ ∧ Z ⊆ U ∧
      ∀ B : (Lang Λ).Substructure N, Strong B → B ≤ U → Z ⊆ B → ∀ t ∈ B, ∀ a u, IsCol Λ c a u →
        IsCol Λ t a u → ∀ x ∈ dif Λ c t, RowInd B U x := by
    by_cases H : ∃ t ∈ U, ∃ a u, IsCol Λ c a u ∧ IsCol Λ t a u
    · obtain ⟨t₀, ht₀, a₀, u₀, hc₀, ht₀'⟩ := H
      have hfin := finite_dif hU.mem hc₀ ht₀'
      choose! Z h1 h2 h3 using fun x (hx : x ∈ dif Λ c t₀) =>
        exists_controls_rowInd hθ.aleph0_le h hU (is_row_of_mem_dif hN hx)
      refine ⟨insert t₀ (⋃ x ∈ dif Λ c t₀, Z x), mk_insert_le.trans_lt (add_lt_of_lt hθ.aleph0_le
        ((card_biUnion_lt_iff_forall_of_isRegular hθ
          (hfin.mk_lt_aleph0.trans_le hθ.aleph0_le)).2 h1) (one_lt_aleph0.trans_le hθ.aleph0_le)),
        Set.insert_subset ht₀ (Set.iUnion₂_subset h2), fun B hB hBU hZ t ht a w hc ht' x hx => ?_⟩
      have hw : u₀ = w := by
        have := hN.sort_unique (Substructure.mem_top _) hc₀.1 hc.1
        injection this
      obtain rfl : a₀ = a := hc₀.2.symm.trans hc.2
      subst hw
      rcases mem_dif_or hc ht₀' hx with h4 | h4
      · exact h3 x h4 B fun y hy => hZ (.inr (Set.mem_biUnion h4 hy))
      · exact RowInd.of_mem (hB.mem_of_mem_dif (hZ (.inl rfl)) ht ht₀' ht' h4) hBU
    · exact ⟨∅, hempty, Set.empty_subset _, fun B _ hBU _ t ht a w hc ht' =>
        absurd ⟨t, hBU ht, a, w, hc, ht'⟩ H⟩
  have hunion {Y Z : Set N} (hY : #Y < θ) (hZ : #Z < θ) : #(Y ∪ Z : Set N) < θ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hθ.aleph0_le hY hZ)
  have hfin : #({markOf Λ c, c} ∩ (U : Set N) : Set N) < θ :=
    (((Set.toFinite _).subset Set.inter_subset_left).mk_lt_aleph0).trans_le hθ.aleph0_le
  obtain ⟨α, hα, hZ⟩ := exists_subset_of_mk_lt hθ hS.mono
    (A := ({markOf Λ c, c} ∩ (U : Set N)) ∪ Z₁ ∪ Z₂) (hunion (hunion hfin hZ₁) hZ₂) (by
      rintro y ((hy | hy) | hy)
      · exact hmem.1 hy.2
      · exact hmem.1 (hZ₁U hy)
      · exact hmem.1 (hZ₂U hy))
  refine ⟨α, hα, fun ν _ h1 => hZ (.inl (.inl ⟨.inl rfl, h1⟩)),
    h₁ _ fun y hy => hZ (.inl (.inr hy)), fun t ht a w hc ht' =>
      ⟨fun h1 => hZ (.inl (.inl ⟨.inr rfl, h1⟩)),
        h₂ _ (hS.strong α hα) (hle hα) (fun y hy => hZ (.inr hy)) t ht a w hc ht'⟩⟩

end

/-! ### Extension -/

/-- **Extension.** Let `M'` be a strong extension of `M`, and let `c ∈ N` be independent from `M`
over `B`. We embed `N` over `M` into the universal extension of `M'`, outside `M'` and such that the
new rows select no new marks of `M'`. Then the image of `c` is independent from `M'` over `B`. -/
theorem extension [Infinite Λ] (hΛ : #Λ ^ #(Kind Λ) = #Λ) : (indep Λ).Extension := by
  intro M M' N i f B c hi hf hB hBc h
  -- data for `M` and for its extension `M'`
  obtain ⟨𝒟, -, ⟨ψ⟩⟩ := exists_data M.card_eq.le M.mem
  obtain ⟨E, φ, hφ⟩ := exists_ext M'.card_eq.le (i.comp ψ.toEmbedding) (strong_comp_equiv hi ψ)
  have hE : #E.toData.El ≤ #Λ := (mk_congr φ.toEquiv).trans_le M'.card_eq.le
  -- `N` embeds into `V E` over `M`, freely from `M'`
  obtain ⟨F, hF, hF1, hF2, hF3⟩ := exists_into_V hΛ hE E.inl E.inl_isPlain N.card_eq.le
    (f.comp ψ.toEmbedding) (strong_comp_equiv hf ψ)
  let k := (V E.toData).inl.toEmb
  let g : M' ↪[Lang Λ] (V E.toData).toData.El := k.comp φ.symm.toEmbedding
  have hg : (aec Λ).IsStrong g := strong_comp_equiv (strong_inl_V hΛ hE) φ.symm
  have hgi : ∀ m, g (i m) = F (f m) := by
    intro m
    obtain ⟨y, rfl⟩ := ψ.surjective m
    refine .trans ?_ (hF1 y).symm
    change k (φ.symm (i (ψ y))) = _
    rw [show i (ψ y) = φ (E.inl.toEmb y) from (hφ y).symm, φ.symm_apply_apply]
  refine ⟨modelV hΛ hE, g, F c, hg,
    ⟨modelV hΛ hE, F, .refl _ _, hF, ?_, fun m => (hgi m).symm, rfl⟩, ?_⟩
  · exact AEC.isStrong_equiv (K := aec Λ) (.refl _ _) (mem_V hΛ hE)
  · change Indep (N := (V E.toData).toData.El) (B.map (g.comp i).toHom) g.toHom.range (F c)
    change Indep (B.map f.toHom) f.toHom.range c at h
    rw [range_comp_equiv] at hF2 hF3
    have hrange' : g.toHom.range = k.toHom.range := range_comp_equiv k φ.symm
    have hmap : B.map (g.comp i).toHom = (B.map f.toHom).map F.toHom := by
      ext p
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨f b, ⟨b, hb, rfl⟩, (hgi b).symm⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb, hgi b⟩
    have hfk {p} (hp : p ∈ f.toHom.range) : F p ∈ k.toHom.range := by
      obtain ⟨m, rfl⟩ := hp
      rw [← hrange']
      exact ⟨i m, hgi m⟩
    have hψM (y) : f (ψ y) ∈ f.toHom.range := ⟨ψ y, rfl⟩
    have hka (a) : k (.mark a) = .mark (.inl a) := Data.Hom.toEmb_mark _ _
    rw [hmap, hrange']
    generalize B.map f.toHom = B₁ at h ⊢
    generalize f.toHom.range = M₁ at h hF2 hF3 hfk hψM
    -- the condition on a row
    have hrow {x} (hx : Is Λ .row x) (h1 : RowInd B₁ M₁ x) :
        RowInd (B₁.map F.toHom) k.toHom.range (F x) := by
      refine ⟨fun h2 => ⟨x, h1.1 (hF2 x h2), rfl⟩, fun h2 a ha ν hν hs => ?_⟩
      have h3 : x ∉ M₁ := fun h3 => h2 (hfk h3)
      obtain ⟨z, rfl⟩ := ha
      obtain ⟨a', rfl, -⟩ := Data.El.is_mark_iff.1 ((is_map_iff k).1 hν)
      obtain ⟨a₀, rfl, h4⟩ := hF3 x h3 hx a' (hka a' ▸ hs)
      refine ⟨_, h1.2 h3 _ (hψM _) (𝒟.kind a₀) ?_ h4, (hF1 (.mark a₀)).trans ?_⟩
      · exact (is_map_iff (f.comp ψ.toEmbedding)).2 (by simp)
      · exact congrArg k (Data.Hom.toEmb_mark _ _)
    refine ⟨fun ν hν h2 => ?_, fun h2 => ?_, ?_⟩
    · rw [← map_markOf] at hν h2 ⊢
      exact ⟨_, h.1 ν ((is_map_iff F).1 hν) (hF2 _ h2), rfl⟩
    · rw [← map_rowOf] at h2 ⊢
      exact hrow ((is_map_iff F).1 h2) (h.2.1 ((is_map_iff F).1 h2))
    · rintro _ ⟨t, ht, rfl⟩ a w hc ht'
      obtain rfl : F (markOf Λ c) = a := by rw [map_markOf]; exact hc.2
      have hc' : IsCol Λ c (markOf Λ c) w := (isCol_map_iff F).1 hc
      have ht'' : IsCol Λ t (markOf Λ c) w := (isCol_map_iff F).1 ht'
      obtain ⟨h1, h2⟩ := h.2.2 t ht _ w hc' ht''
      refine ⟨fun h3 => ⟨c, h1 (hF2 c h3), rfl⟩, fun y hy => ?_⟩
      have hy' : y ∈ F '' dif Λ c t := by rwa [← dif_map F hF hc' ht'']
      obtain ⟨x, hx, rfl⟩ := hy'
      exact hrow (is_row_of_mem_dif N.mem.1 hx) (h2 x hx)

/-! ### Selection in the staged structure -/

/-- Selection in the staged structure: a row whose stage is not in `U` selects, among the marks
with stage in `U`, exactly those in its set. -/
theorem sel_stageSet [Infinite Λ] {T : Type u} [LinearOrder T] {U : Set T} {hU : IsLowerSet U}
    {x : StagedRow Λ T} (hx : x.stage ∉ U) {a : T × Kind Λ × Λ} (ha : a.1 ∈ U) :
    Sel (stageSet (Λ := Λ) U hU) (.row x) (.mark a) ↔ a ∈ x.sel := by
  refine Data.Hom.sel_iff (stagedHom U hU) (fun i y hy => ?_) ?_ ⟨a, ha⟩
  · exact ⟨⟨y, hU (i.1.supp_le y hy) i.2⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact hx y.2

end P0083
