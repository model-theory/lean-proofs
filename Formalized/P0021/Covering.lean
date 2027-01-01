module

public import Formalized.P0021.OneVariable
import Formalized.Common.EncardUnion

/-!
# Sets that are covered by the residue field

Let `K` be an algebraically closed field with a nontrivial valuation, `k` its residue field, and `Y`
a sort of `K`. A subset `A` of `Y` is *covered by `k`* (`P0021.Cov K A`) if there is a definable
family of subsets of `Y` with at most `N` elements, indexed by a power of `k`, whose union contains
`A`. If `A` is definable and `K` is saturated, this means that `A` is contained in the algebraic
closure of `k` and finitely many parameters.

We also define when `A` is in a *finite-to-finite correspondence* with a subset of a power of a sort
`S` (`P0021.Corr K S A`). The paper says that `A` is locally interalgebraic with `S` if some
infinite definable subset of `A` has this property.

* `P0021.finite_of_cov_Γ`, `P0021.finite_of_cov_K`, `P0021.finite_of_cov_D`: a definable subset of
  the value group, of `K`, or of `K/O` that is covered by `k` is finite. For `K/O` this contains
  Lemma 3.4 (i) of the paper: there is no definable map with finite fibres from a ball of `K/O` to
  the residue field.
* `P0021.exists_encard_iUnion_le`: for a definable family of sets that are covered by `k` in the
  same way there is a bound for the size of the finite ones.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable (K : Type u) [Field K] [ValuedField K]

/-- The subset `A` of a sort is covered by the residue field: it is contained in the union of a
definable family of sets with at most `N` elements that is indexed by a power of the residue
field. -/
def Cov {Y : Type*} [PlotSpace valLang K Y] (A : Set Y) : Prop :=
  ∃ (r N : ℕ) (Z : (Fin r → k K) → Set Y), Def[K] Z ∧ (∀ α, (Z α).encard ≤ N) ∧ A ⊆ ⋃ α, Z α

/-- The subset `A` of the sort `Y` is in a finite-to-finite correspondence with a subset of a power
of the sort `S`: there is a definable relation such that every element of `A` is related to an
element of the power of `S`, and there are at most `N` elements that are related to a given one, on
both sides. -/
def Corr (S : Type*) [PlotSpace valLang K S] {Y : Type*} [PlotSpace valLang K Y] (A : Set Y) :
    Prop :=
  ∃ (ι : Type) (_ : Finite ι) (N : ℕ) (G : Set (Y × (ι → S))), DefSet[K] G ∧
    (∀ a, {y | (a, y) ∈ G}.encard ≤ N) ∧ (∀ y, {a | (a, y) ∈ G}.encard ≤ N) ∧
    ∀ a ∈ A, ∃ y, (a, y) ∈ G

variable {K}
variable {X Y Y' : Type*} [PlotSpace valLang K X] [PlotSpace valLang K Y] [PlotSpace valLang K Y']
  [IsSort valLang K X] [IsSort valLang K Y] [IsSort valLang K Y'] {A B : Set Y}

/-! ### Rules -/

omit [IsSort valLang K Y] in
theorem Cov.mono (h : Cov K B) (hAB : A ⊆ B) : Cov K A := by
  obtain ⟨r, N, Z, hZ, hN, h⟩ := h
  exact ⟨r, N, Z, hZ, hN, hAB.trans h⟩

omit [IsSort valLang K X] in
/-- A finite set in a sort is definable. -/
theorem defSet_of_finite (h : A.Finite) : DefSet[K] A :=
  .of_finite h fun s _ => by fun_prop

/-- A finite set is covered by the residue field. -/
theorem Cov.of_finite (h : A.Finite) : Cov K A := by
  refine ⟨0, A.ncard, fun _ => A, .const_set (defSet_of_finite h), fun _ => ?_, fun a ha =>
    mem_iUnion.2 ⟨default, ha⟩⟩
  rw [h.cast_ncard_eq]

omit [IsSort valLang K Y] in
/-- If every element of `A` is related to an element of `B`, and at most `N` elements are related to
a given element, and if `B` is covered by the residue field, then `A` is, too. -/
theorem Cov.of_relation {B : Set Y'} (hB : Cov K B) {A : Set Y} {G : Set (Y × Y')}
    (hG : DefSet[K] G) {N : ℕ} (hN : ∀ y, {a | (a, y) ∈ G}.encard ≤ N)
    (h : ∀ a ∈ A, ∃ y ∈ B, (a, y) ∈ G) : Cov K A := by
  obtain ⟨r, M, Z, hZ, hM, hBZ⟩ := hB
  refine ⟨r, M * N, fun α => {a | ∃ y, y ∈ Z α ∧ (a, y) ∈ G}, by fun_prop (disch := assumption),
    fun α => ?_, fun a ha => ?_⟩
  · have h₁ : {a | ∃ y, y ∈ Z α ∧ (a, y) ∈ G} = ⋃ y ∈ Z α, {a | (a, y) ∈ G} := by
      ext a; simp
    refine (congrArg encard h₁).trans_le ?_
    rw [Nat.cast_mul]
    exact encard_biUnion_le_mul (hM α) fun y _ => hN y
  · obtain ⟨y, hy, hay⟩ := h a ha
    obtain ⟨α, hα⟩ := mem_iUnion.1 (hBZ hy)
    exact mem_iUnion.2 ⟨α, y, hα, hay⟩

/-- The image of a covered set under a definable map is covered. -/
theorem Cov.image {B : Set Y'} (hB : Cov K B) {f : Y' → Y} (hf : Def[K] f) : Cov K (f '' B) := by
  refine hB.of_relation (G := {p | f p.2 = p.1}) (N := 1) (by
    change Def[K] fun p : Y × Y' => f p.2 = p.1
    fun_prop) (fun y => ?_) ?_
  · rw [Nat.cast_one, encard_le_one_iff]
    exact fun a b ha hb => ha.symm.trans hb
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

omit [IsSort valLang K Y] [IsSort valLang K Y'] in
/-- Products of covered sets are covered. -/
theorem Cov.prod {A : Set Y} {B : Set Y'} (hA : Cov K A) (hB : Cov K B) : Cov K (A ×ˢ B) := by
  obtain ⟨r, N, Z, hZ, hN, h⟩ := hA
  obtain ⟨r', N', Z', hZ', hN', h'⟩ := hB
  refine ⟨r + r', N * N', fun α => {p | p.1 ∈ Z (fun i => α (Fin.castAdd r' i)) ∧
    p.2 ∈ Z' fun i => α (Fin.natAdd r i)}, by fun_prop, fun α => ?_, ?_⟩
  · change (Z _ ×ˢ Z' _).encard ≤ _
    rw [encard_prod, Nat.cast_mul]
    exact mul_le_mul' (hN _) (hN' _)
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain ⟨α, hα⟩ := mem_iUnion.1 (h ha)
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (h' hb)
    exact mem_iUnion.2 ⟨Fin.append α β, by simpa using ⟨hα, hβ⟩⟩

omit [IsSort valLang K Y] in
theorem Cov.union (hA : Cov K A) (hB : Cov K B) : Cov K (A ∪ B) := by
  obtain ⟨r, N, Z, hZ, hN, h⟩ := hA
  obtain ⟨r', N', Z', hZ', hN', h'⟩ := hB
  refine ⟨r + r', N + N', fun α => {p | p ∈ Z (fun i => α (Fin.castAdd r' i)) ∨
    p ∈ Z' fun i => α (Fin.natAdd r i)}, by fun_prop, fun α => ?_, ?_⟩
  · refine (encard_union_le _ _).trans ?_
    rw [Nat.cast_add]
    exact add_le_add (hN _) (hN' _)
  · rintro a (ha | ha)
    · obtain ⟨α, hα⟩ := mem_iUnion.1 (h ha)
      exact mem_iUnion.2 ⟨Fin.append α 0, .inl (by simpa using hα)⟩
    · obtain ⟨α, hα⟩ := mem_iUnion.1 (h' ha)
      exact mem_iUnion.2 ⟨Fin.append 0 α, .inr (by simpa using hα)⟩

/-! ### Orthogonality -/

variable [IsAlgClosed K]

/-- A definable subset of the residue field that is infinite has a finite complement. -/
theorem finite_or_finite_compl_k {S : Set (k K)} (hS : DefSet[K] S) : S.Finite ∨ Sᶜ.Finite := by
  obtain ⟨N, hN⟩ := exists_encard_le_k (X := K) (S := fun _ => S)
    (by fun_prop (disch := assumption))
  exact (hN 0).imp finite_of_encard_le_coe finite_of_encard_le_coe

/-- If an interval is covered by finite sets that are indexed by the residue field, then almost all
of these sets have at least `n` elements in the interval. -/
private theorem eventually_le_encard_inter {W : k K → Set (Γ K)} (hW : Def[K] W)
    (hfin : ∀ β, (W β).Finite) (n : ℕ) : ∀ {γ γ' : Γ K}, γ < γ' → Icc γ γ' ⊆ ⋃ β, W β →
      ∀ᶠ β in Filter.cofinite, (n : ℕ∞) ≤ (W β ∩ Icc γ γ').encard := by
  -- almost all sets meet the interval
  have h₁ {γ γ' : Γ K} (h : γ < γ') (hc : Icc γ γ' ⊆ ⋃ β, W β) :
      ∀ᶠ β in Filter.cofinite, (W β ∩ Icc γ γ').Nonempty := by
    refine (finite_or_finite_compl_k (S := {β | ∃ δ, δ ∈ W β ∧ (γ ≤ δ ∧ δ ≤ γ')}) (by
      change Def[K] fun β => ∃ δ, δ ∈ W β ∧ (γ ≤ δ ∧ δ ≤ γ')
      fun_prop)).resolve_left fun h₂ => Icc_infinite h ?_
    refine (h₂.biUnion fun β _ => hfin β).subset fun δ hδ => ?_
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (hc hδ)
    exact mem_biUnion (x := β) ⟨δ, hβ, hδ⟩ hβ
  induction n with
  | zero => exact fun _ _ => .of_forall fun β => by simp
  | succ n ih =>
    intro γ γ' h hc
    obtain ⟨δ, hγδ, hδγ'⟩ := exists_between h
    obtain ⟨δ', hδδ', hδ'γ'⟩ := exists_between hδγ'
    have hs₁ : Icc γ δ ⊆ Icc γ γ' := Icc_subset_Icc_right hδγ'.le
    have hs₂ : Icc δ' γ' ⊆ Icc γ γ' := Icc_subset_Icc_left (hγδ.trans hδδ').le
    filter_upwards [h₁ hγδ (hs₁.trans hc), ih hδ'γ' (hs₂.trans hc)] with β h₂ h₃
    have hd : Disjoint (W β ∩ Icc δ' γ') (W β ∩ Icc γ δ) := by
      refine disjoint_left.2 fun x hx hx' => ?_
      exact (hx.2.1.trans hx'.2.2).not_gt hδδ'
    calc ((n + 1 : ℕ) : ℕ∞) = n + 1 := by push_cast; rfl
      _ ≤ (W β ∩ Icc δ' γ').encard + (W β ∩ Icc γ δ).encard :=
        add_le_add h₃ (one_le_encard_iff_nonempty.2 h₂)
      _ = ((W β ∩ Icc δ' γ') ∪ (W β ∩ Icc γ δ)).encard := (encard_union_eq hd).symm
      _ ≤ _ := encard_le_encard (union_subset (inter_subset_inter_right _ hs₂)
        (inter_subset_inter_right _ hs₁))

/-- A definable subset of the value group that is covered by finite sets indexed by the residue
field is finite. -/
private theorem finite_of_subset_iUnion {Δ : Set (Γ K)} (hΔ : DefSet[K] Δ) {W : k K → Set (Γ K)}
    (hW : Def[K] W) {N : ℕ} (hN : ∀ β, (W β).encard ≤ N) (h : Δ ⊆ ⋃ β, W β) : Δ.Finite := by
  obtain ⟨N', hN'⟩ := exists_interval_Γ (X := K) (S := fun _ => Δ)
    (by fun_prop (disch := assumption))
  rcases hN' 0 with h₁ | ⟨γ, γ', hγ, hΔ'⟩
  · exact finite_of_encard_le_coe h₁
  · obtain ⟨β, hβ⟩ := (eventually_le_encard_inter hW (fun β => finite_of_encard_le_coe (hN β))
      (N + 1) hγ (hΔ'.trans h)).exists
    have h₂ := (hβ.trans (encard_le_encard inter_subset_left)).trans (hN β)
    exact absurd h₂ (by exact_mod_cast Nat.not_succ_le_self N)

/-- **The residue field is orthogonal to the value group.** A definable subset of the value group
that is covered by the residue field is finite. -/
theorem finite_of_cov_Γ {Δ : Set (Γ K)} (hΔ : DefSet[K] Δ) (h : Cov K Δ) : Δ.Finite := by
  obtain ⟨r, N, Z, hZ, hN, h⟩ := h
  induction r generalizing N with
  | zero =>
    refine (finite_of_encard_le_coe (hN default)).subset (h.trans (iUnion_subset fun α => ?_))
    rw [Subsingleton.elim α default]
  | succ r ih =>
    -- the elements of `Δ` that belong to a set with the last coordinates `α`
    let U (α : Fin r → k K) : Set (Γ K) := {γ | γ ∈ Δ ∧ ∃ β, γ ∈ Z (Fin.cons β α)}
    have hU : Def[K] U := by
      have h₁ : Def[K] fun p : ((Fin r → k K) × Γ K) × k K =>
          (Fin.cons p.2 p.1.1 : Fin (r + 1) → k K) := by fun_prop
      refine .ofPred (.and (by fun_prop (disch := assumption)) (.exists_sort ?_))
      exact .mem (hZ.comp h₁) (by fun_prop)
    have hUfin (α : Fin r → k K) : (U α).Finite := by
      refine finite_of_subset_iUnion (W := fun β => Z (Fin.cons β α)) ?_ ?_
        (fun β => hN _) fun γ hγ => ?_
      · exact hU.isDefinableSetOver (by fun_prop)
      · exact hZ.comp (.finCons (by fun_prop) (by fun_prop))
      · obtain ⟨β, hβ⟩ := hγ.2
        exact mem_iUnion.2 ⟨β, hβ⟩
    obtain ⟨N', hN'⟩ := exists_interval_Γ hU
    refine ih N' U hU (fun α => (hN' α).resolve_right ?_) fun γ hγ => ?_
    · rintro ⟨γ, γ', hγ, hs⟩
      exact Icc_infinite hγ ((hUfin α).subset hs)
    · obtain ⟨α, hα⟩ := mem_iUnion.1 (h hγ)
      refine mem_iUnion.2 ⟨Fin.tail α, hγ, α 0, ?_⟩
      rwa [Fin.cons_self_tail]

/-- A definable subset of `K` that is covered by the residue field is finite. -/
theorem finite_of_cov_K {S : Set K} (hS : DefSet[K] S) (h : Cov K S) : S.Finite := by
  obtain ⟨N, hN⟩ := exists_ball_K (X := K) (S := fun _ => S) (by fun_prop (disch := assumption))
  rcases hN 0 with h₁ | ⟨x, -, ρ, hρ, hxρ⟩
  · exact finite_of_encard_le_coe h₁
  -- the distances from the centre of a ball in `S` form an interval that is covered
  have h₂ : Cov K (Iio ρ) := (h.image (f := fun y => v (y - x)) (by fun_prop)).mono fun γ hγ => by
    obtain ⟨y, rfl⟩ := v_surjective γ
    exact ⟨y + x, hxρ _ (by simpa using hγ), by simp⟩
  have h₃ := finite_of_cov_Γ (by
    change Def[K] fun γ : Γ K => γ < ρ
    fun_prop) h₂
  exact (Ioo_infinite (pos_iff_ne_zero.2 hρ) (h₃.subset Ioo_subset_Iio_self)).elim

/-- A definable subset of `K/O` that is covered by the residue field is finite. -/
theorem finite_of_cov_D {S : Set (D K)} (hS : DefSet[K] S) (h : Cov K S) : S.Finite := by
  obtain ⟨N, hN⟩ := exists_ball_D (X := K) (S := fun _ => S) (by fun_prop (disch := assumption))
  rcases hN 0 with h₁ | ⟨x, ρ, hρ, hxρ⟩
  · exact finite_of_encard_le_coe h₁
  have h₂ : Cov K (Ioo 1 ρ) := by
    refine h.of_relation (G := {p : Γ K × D K | 1 < p.1 ∧ ∃ y, mkD y = p.2 ∧ v (y - x) = p.1})
      (N := 1) (by
        change Def[K] fun p : Γ K × D K => 1 < p.1 ∧ ∃ y, mkD y = p.2 ∧ v (y - x) = p.1
        fun_prop) (fun d => ?_) fun γ hγ => ?_
    · rw [Nat.cast_one, encard_le_one_iff]
      rintro γ γ' ⟨h₂ : 1 < γ, y, h₀ : mkD y = d, h₃ : v (y - x) = γ⟩
        ⟨-, y', h₅ : mkD y' = d, h₆ : v (y' - x) = γ'⟩
      have h₇ : v (y' - y) < v (y - x) := by
        rw [h₃]
        exact (mkD_eq_mkD.1 (h₅.trans h₀.symm)).trans_lt h₂
      rw [← h₃, ← h₆, v_sub_eq_of_lt h₇]
    · obtain ⟨y, rfl⟩ := v_surjective γ
      exact ⟨mkD (y + x), hxρ _ (by simpa using hγ.2), hγ.1, y + x, rfl, by simp⟩
  have h₃ := finite_of_cov_Γ (by
    change Def[K] fun γ : Γ K => 1 < γ ∧ γ < ρ
    fun_prop) h₂
  exact (Ioo_infinite hρ h₃).elim

/-! ### Uniform finiteness -/

/-- The case of one variable from the residue field of `exists_encard_iUnion_le`. -/
private theorem exists_encard_iUnion_le_one {N : ℕ} {W : X → k K → Set Y}
    (hW : Def[K] fun p : X × k K => W p.1 p.2) (hN : ∀ c β, (W c β).encard ≤ N) :
    ∃ N' : ℕ, ∀ c, (⋃ β, W c β).Finite → (⋃ β, W c β).encard ≤ N' := by
  -- the elements `β'` that belong to the same set as `β`
  let E (c : X) (β : k K) : Set (k K) := {β' | W c β' = W c β}
  have hE : Def[K] fun p : X × k K => E p.1 p.2 := by
    refine .ofPred ?_
    simp only [Set.ext_iff]
    refine .forall_sort (.iff ?_ ?_)
    · exact .mem (hW.comp (g := fun q : ((X × k K) × k K) × Y => (q.1.1.1, q.1.2)) (by fun_prop))
        (by fun_prop)
    · exact .mem (hW.comp (g := fun q : ((X × k K) × k K) × Y => (q.1.1.1, q.1.1.2))
        (by fun_prop)) (by fun_prop)
  obtain ⟨N₀, hN₀⟩ := exists_encard_le_k hE
  let F (c : X) : Set (k K) := {β | (E c β).encard ≤ N₀}
  obtain ⟨N₁, hN₁⟩ := exists_encard_le_k (S := F) (.ofPred (.encard_le hE))
  refine ⟨(N₁ + 1) * N, fun c hc => ?_⟩
  -- if the union is finite, then only finitely many sets belong to few elements `β`
  have hF : (F c).Finite := by
    have h₁ : (W c '' F c).Finite := hc.finite_subsets.subset (by
      rintro _ ⟨β, -, rfl⟩
      exact subset_iUnion (W c) β)
    refine (h₁.preimage' ?_).subset (subset_preimage_image _ _)
    rintro _ ⟨β, hβ, rfl⟩
    exact finite_of_encard_le_coe hβ
  have hF' : (F c).encard ≤ N₁ := (hN₁ c).resolve_right fun h => by
    have h₁ := hF.union (finite_of_encard_le_coe h)
    rw [union_compl_self] at h₁
    exact infinite_univ h₁
  -- all other sets are equal
  obtain ⟨β₀, hβ₀⟩ := hF.infinite_compl.nonempty
  have h₂ (β : k K) (hβ : β ∉ F c) : W c β = W c β₀ := by
    have h₃ (β) (hβ : β ∉ F c) : (E c β)ᶜ.Finite :=
      finite_of_encard_le_coe ((hN₀ (c, β)).resolve_left hβ)
    obtain ⟨β', hβ'⟩ := ((h₃ β hβ).union (h₃ β₀ hβ₀)).infinite_compl.nonempty
    rw [compl_union, compl_compl, compl_compl] at hβ'
    exact hβ'.1.symm.trans hβ'.2
  calc (⋃ β, W c β).encard ≤ (⋃ β ∈ insert β₀ (F c), W c β).encard := by
        refine encard_le_encard (iUnion_subset fun β => ?_)
        by_cases hβ : β ∈ F c
        · exact subset_biUnion_of_mem (u := W c) (mem_insert_of_mem _ hβ)
        · rw [h₂ β hβ]
          exact subset_biUnion_of_mem (u := W c) (mem_insert β₀ _)
    _ ≤ ((N₁ + 1 : ℕ) : ℕ∞) * N := by
        refine encard_biUnion_le_mul ((encard_insert_le _ _).trans ?_) fun β _ => hN c β
        rw [Nat.cast_add, Nat.cast_one]
        exact add_le_add_left hF' 1
    _ = _ := by push_cast; rfl

/-- A bound for the size of the finite members of a definable family of sets that are covered by the
residue field in the same way. -/
theorem exists_encard_iUnion_le {r N : ℕ} {Z : X → (Fin r → k K) → Set Y}
    (hZ : Def[K] fun p : X × (Fin r → k K) => Z p.1 p.2) (hN : ∀ c α, (Z c α).encard ≤ N) :
    ∃ N' : ℕ, ∀ c, (⋃ α, Z c α).Finite → (⋃ α, Z c α).encard ≤ N' := by
  induction r generalizing N with
  | zero =>
    refine ⟨N, fun c _ => (encard_le_encard (iUnion_subset fun α => ?_)).trans (hN c default)⟩
    rw [Subsingleton.elim α default]
  | succ r ih =>
    have hZ' : Def[K] fun q : (X × (Fin r → k K)) × k K => Z q.1.1 (Fin.cons q.2 q.1.2) :=
      hZ.comp (g := fun q : (X × (Fin r → k K)) × k K =>
        (q.1.1, (Fin.cons q.2 q.1.2 : Fin (r + 1) → k K))) (by fun_prop)
    obtain ⟨N₁, hN₁⟩ := exists_encard_iUnion_le_one (X := X × (Fin r → k K))
      (W := fun p β => Z p.1 (Fin.cons β p.2)) hZ' fun p β => hN _ _
    -- the finite unions over the first coordinate
    let U (c : X) (α : Fin r → k K) : Set Y := {y | ∃ β, y ∈ Z c (Fin.cons β α)}
    have hU : Def[K] fun p : X × (Fin r → k K) => U p.1 p.2 := by
      refine .ofPred (.exists_sort (.mem (hZ'.comp (g := fun q : ((X × (Fin r → k K)) × Y) × k K =>
        (q.1.1, q.2)) (by fun_prop)) (by fun_prop)))
    have hU' (c : X) (α : Fin r → k K) : U c α = ⋃ β, Z c (Fin.cons β α) := by ext y; simp [U]
    obtain ⟨N₂, hN₂⟩ := ih (N := N₁) (Z := fun c α => {y | (U c α).encard ≤ N₁ ∧ y ∈ U c α})
      (.ofPred (.and ((DefinableOver.encard_le hU).comp .fst) (.mem (hU.comp .fst) .snd)))
      (fun c α => by
        by_cases h : (U c α).encard ≤ N₁
        · simp [h]
        · simp [h])
    refine ⟨N₂, fun c hc => ?_⟩
    have hUc (α : Fin r → k K) : (U c α).encard ≤ N₁ := by
      rw [hU']
      exact hN₁ (c, α) (hc.subset (iUnion_subset fun β => subset_iUnion (Z c) _))
    have h₁ : (⋃ α, Z c α) = ⋃ α, {y | (U c α).encard ≤ N₁ ∧ y ∈ U c α} := by
      ext y
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨α, hα⟩
        exact ⟨Fin.tail α, hUc _, α 0, by rwa [Fin.cons_self_tail]⟩
      · rintro ⟨α, -, β, hβ⟩
        exact ⟨_, hβ⟩
    rw [h₁] at hc ⊢
    exact hN₂ c hc

end P0021
