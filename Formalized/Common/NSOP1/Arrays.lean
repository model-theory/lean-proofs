module

public import Formalized.Common.NSOP1.Entries
import Formalized.Common.NTP2Models
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import TauCeti.ModelTheory.Satisfiability

/-!
# Arrays that give SOP₁

* `FirstOrder.Language.IsNSOP1In L 𝕄`: no formula has the property SOP₁ in the monster model `𝕄`. If
  `𝕄` is a model of an NSOP₁ theory, then this is true
  (`FirstOrder.Language.Theory.IsNSOP1.isNSOP1In`), because a formula with SOP₁ in some model of a
  theory has SOP₁ in a model in the least possible universe
  (`FirstOrder.Language.Formula.HasSOPOneIn.hasSOPOne`).
* `FirstOrder.Language.exists_not_pairArray` and `FirstOrder.Language.exists_not_kArray`: two kinds
  of arrays of tuples that do not exist with arbitrary finite length if no formula has SOP₁. The
  first one is used for the independence theorem, the second one for Kim's lemma and for symmetry.
* `FirstOrder.Language.AgreeOn`: two tuples satisfy the same formulas from a finite set of formulas.
  `FirstOrder.Language.exists_not_kArray_of_agreeOn` is the second theorem with this notion. In this
  form it is used in the proofs of symmetry and of the lemma on joint extensions.

The two theorems on arrays are finite versions of Lemma 2.2 and Lemma 2.3 of I. Kaplan and N.
Ramsey, *On Kim-independence*, J. Eur. Math. Soc. 22 (2020), 1423–1474, in the numbering of
arXiv:1702.03894v2. The proofs follow the paper, but they use finite arrays of arbitrary length
where the paper uses indiscernible sequences.

For the first theorem we construct finite trees of tuples, from the leaves to the root
(`FirstOrder.Language.exists_tree_of_conjOver`), and use compactness
(`FirstOrder.Language.IsSaturated.hasSOPOneIn_of_forall_nat`).

The second theorem follows from the first one. Otherwise there are arrays `cᵢ`, `dᵢ` of any finite
length such that the formulas `φ(x; c₀), φ(x; c₁), …` have a common solution, but no `k` of the
formulas `φ(x; dᵢ)` have one. We show by induction on `r` that there are also such arrays for which
the formulas `φ(x; d₀), …, φ(x; dᵣ₋₁), φ(x; cᵣ), φ(x; cᵣ₊₁), …` have a common solution: if this is
true for `r`, but not for `r + 1`, then a long array for `r` can be divided into blocks that
contradict the first theorem. For `r = k` this is absurd.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {α : Type u₁} {β : Type u₂}
  {γ : Type u₃}

/-! ### Auxiliary lemmas -/

/-- Let `f` be a finite family of tuples of indices. The formula on the left side says about a
family `z` of elements that the formulas `φ(x; z ∘ f i)` have a common solution. -/
private theorem realize_relabel_commonSolution [Finite α] {J : Type u₃} (φ : L.Formula (α ⊕ β))
    {ι : Type*} [Finite ι] (f : ι → β → J) (z : J → 𝕄) :
    ((φ.commonSolution ι).relabel fun q : ι × β => f q.1 q.2).Realize z ↔
      ∃ a : α → 𝕄, ∀ i, φ.Realize (Sum.elim a (z ∘ f i)) :=
  Formula.realize_relabel.trans Formula.realize_commonSolution

/-- **Compactness for properties.** Let `P i`, for `i` in a directed set, be properties of small
families in a saturated structure that become stronger if `i` becomes larger. If each `P i` is true
for some family, then there is a family `z` that can be approximated by families with these
properties: for each `i` and each formula `χ` there is a family `y` with the property `P i` such
that `χ` has the same truth value for `y` and for `z`. -/
theorem IsSaturated.exists_forall_exists_realize_iff {κ : Cardinal.{w}} (h : L.IsSaturated κ 𝕄)
    (hκ : ℵ₀ ≤ κ) {J : Type u₂} (hJ : lift.{w} #J < lift.{u₂} κ) {I : Type u₃} [Preorder I]
    [IsDirectedOrder I] [Nonempty I] {P : I → (J → 𝕄) → Prop} (hP : Antitone P)
    (hne : ∀ i, ∃ y, P i y) :
    ∃ z : J → 𝕄, ∀ (i : I) (χ : L.Formula J), ∃ y, P i y ∧ (χ.Realize z ↔ χ.Realize y) := by
  classical
  -- the formulas that follow from one of the properties are finitely satisfiable
  obtain ⟨z, hz⟩ := h.exists_realize_of_small hκ (ι := Empty) (lift_mk_lt_of_finite hκ) hJ
    Empty.elim {ψ | ∃ i, ∀ y, P i y → ψ.Realize (Sum.elim Empty.elim y)} fun s hs => by
      choose! i hi using hs
      obtain ⟨j, hj⟩ := (s.image i).exists_le
      obtain ⟨y, hy⟩ := hne j
      exact ⟨y, fun ψ hψ => hi hψ y (hP (hj _ (Finset.mem_image_of_mem i hψ)) y hy)⟩
  have key (i : I) (χ : L.Formula J) (hχ : ∀ y, P i y → χ.Realize y) : χ.Realize z := by
    have := hz (χ.relabel Sum.inr) ⟨i, fun y hy => by
      rw [Formula.realize_relabel, Sum.elim_comp_inr]
      exact hχ y hy⟩
    rwa [Formula.realize_relabel, Sum.elim_comp_inr] at this
  refine ⟨z, fun i χ => ?_⟩
  by_contra H
  by_cases hχ : χ.Realize z
  · exact Formula.realize_not.1 (key i χ.not fun y hy => Formula.realize_not.2 fun hy' =>
      H ⟨y, hy, iff_of_true hχ hy'⟩) hχ
  · exact hχ (key i χ fun y hy => by_contra fun hy' => H ⟨y, hy, iff_of_false hχ hy'⟩)

/-- Let the family `z` be approximated by families with the property `P` as in the last theorem.
Then some family `y` with the property `P` agrees with `z` on the question whether finitely many
formulas `φ(x; z ∘ f i)` have a common solution. -/
private theorem exists_and_exists_forall_realize_iff [Finite α] {J : Type u₃} {P : (J → 𝕄) → Prop}
    {z : J → 𝕄} (hz : ∀ χ : L.Formula J, ∃ y, P y ∧ (χ.Realize z ↔ χ.Realize y))
    (φ : L.Formula (α ⊕ β)) {ι : Type*} [Finite ι] (f : ι → β → J) :
    ∃ y, P y ∧ ((∃ a : α → 𝕄, ∀ i, φ.Realize (Sum.elim a (z ∘ f i))) ↔
      ∃ a : α → 𝕄, ∀ i, φ.Realize (Sum.elim a (y ∘ f i))) := by
  simpa only [realize_relabel_commonSolution] using
    hz ((φ.commonSolution ι).relabel fun q : ι × β => f q.1 q.2)

/-! ### SOP₁ in different models -/

/-- By definition, the formula `φ(x; y)` has the property SOP₁ in the theory `T` if it has this
property in a model of `T` in the least universe that contains the language and the variables. By
compactness it suffices to find a model in any universe. -/
theorem Formula.HasSOPOneIn.hasSOPOne [Finite α] {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    [Nonempty 𝕄] [𝕄 ⊨ T] (h : φ.HasSOPOneIn 𝕄) : T.HasSOPOne φ := by
  obtain ⟨b, hpath, hsplit⟩ := h
  -- We take a family with the same type in a model in the least universe. The variables from `α`
  -- only serve to get the right universe.
  obtain ⟨N, z, hz⟩ := Theory.exists_modelType_forall_realize_of_finset (T := T)
    {χ : L.Formula (α ⊕ List Bool × β) |
      χ.Realize (Sum.elim (fun _ => Classical.arbitrary 𝕄) fun p => b p.1 p.2)}
    fun s hs => ⟨.of T 𝕄, _, fun χ hχ => hs hχ⟩
  have key {ι : Type} [Finite ι] (f : ι → List Bool) :
      (∃ a : α → 𝕄, ∀ i, φ.Realize (Sum.elim a (b (f i)))) ↔
        ∃ a : α → N, ∀ i, φ.Realize (Sum.elim a fun y => z (.inr (f i, y))) :=
    (realize_relabel_commonSolution φ (fun i y => .inr (f i, y)) _).symm.trans
      ((SameType.of_forall_imp hz _).trans
        (realize_relabel_commonSolution φ (fun i y => .inr (f i, y)) z))
  refine ⟨N, inferInstance, inferInstance, inferInstance, fun s y => z (.inr (s, y)),
    fun s => ?_, fun s t hst => ?_⟩
  · obtain ⟨a, ha⟩ := hpath s
    obtain ⟨a', ha'⟩ := (key fun t : {t // t ∈ s.inits} => t.1).1
      ⟨a, fun t => ha _ ((List.mem_inits _ _).1 t.2)⟩
    exact ⟨a', fun t ht => ha' ⟨t, (List.mem_inits _ _).2 ht⟩⟩
  · rintro ⟨a, ha, ha'⟩
    obtain ⟨a', ha'⟩ := (key fun i : Bool => cond i t (s ++ [true])).2
      ⟨a, by rintro (_ | _) <;> assumption⟩
    exact hsplit s t hst ⟨a', ha' true, ha' false⟩

/-- **Finite trees suffice.** Let `𝕄` be saturated. Suppose that for each `N` there are tuples `bₛ`
that have the properties required for SOP₁ as far as the sequences `s` of length less than `N` are
concerned. Then the formula `φ(x; y)` has the property SOP₁ in `𝕄`. -/
theorem IsSaturated.hasSOPOneIn_of_forall_nat [Finite α] {κ : Cardinal.{w}}
    (h : L.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ) (hβ : lift.{w} #β < lift.{u₂} κ) {φ : L.Formula (α ⊕ β)}
    (hφ : ∀ N : ℕ, ∃ b : List Bool → β → 𝕄,
      (∀ s, s.length < N → ∃ a : α → 𝕄, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
      ∀ s t, t.length < N → s ++ [false] <+: t →
        ¬ ∃ a : α → 𝕄, φ.Realize (Sum.elim a (b t)) ∧ φ.Realize (Sum.elim a (b (s ++ [true])))) :
    φ.HasSOPOneIn 𝕄 := by
  obtain ⟨z, hz⟩ := h.exists_forall_exists_realize_iff hκ.le (J := List Bool × β)
    (lift_mk_prod_lt hκ.le (lift_mk_lt_of_countable hκ) hβ) (I := ℕ)
    (P := fun N z =>
      (∀ s, s.length < N → ∃ a : α → 𝕄, ∀ t, t <+: s → φ.Realize (Sum.elim a fun y => z (t, y))) ∧
      ∀ s t, t.length < N → s ++ [false] <+: t →
        ¬ ∃ a : α → 𝕄, φ.Realize (Sum.elim a fun y => z (t, y)) ∧
          φ.Realize (Sum.elim a fun y => z (s ++ [true], y)))
    (fun N N' hN z hz => ⟨fun s hs => hz.1 s (hs.trans_le hN),
      fun s t ht => hz.2 s t (ht.trans_le hN)⟩)
    fun N => (hφ N).elim fun b hb => ⟨fun p => b p.1 p.2, hb⟩
  refine ⟨fun s y => z (s, y), fun s => ?_, fun s t hst => ?_⟩
  · obtain ⟨y, hy, hzy⟩ := exists_and_exists_forall_realize_iff (hz (s.length + 1)) φ
      fun (t : {t // t ∈ s.inits}) x => (t.1, x)
    obtain ⟨a, ha⟩ := hy.1 s s.length.lt_succ_self
    obtain ⟨a', ha'⟩ := hzy.2 ⟨a, fun t => ha _ ((List.mem_inits _ _).1 t.2)⟩
    exact ⟨a', fun t ht => ha' ⟨t, (List.mem_inits _ _).2 ht⟩⟩
  · rintro ⟨a, ha, ha'⟩
    obtain ⟨y, hy, hzy⟩ := exists_and_exists_forall_realize_iff (hz (t.length + 1)) φ
      fun (i : Bool) x => (cond i t (s ++ [true]), x)
    obtain ⟨a', ha'⟩ := hzy.1 ⟨a, by rintro (_ | _) <;> assumption⟩
    exact hy.2 s t t.length.lt_succ_self hst ⟨a', ha' true, ha' false⟩

variable (L 𝕄) in
/-- No formula in finitely many variables has the property **SOP₁** in `𝕄`. -/
class IsNSOP1In : Prop where
  not_hasSOPOneIn (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) : ¬ φ.HasSOPOneIn 𝕄

/-- In a model of an NSOP₁ theory no formula has the property SOP₁. -/
theorem Theory.IsNSOP1.isNSOP1In {T : L.Theory} (hT : T.IsNSOP1) [Nonempty 𝕄] [𝕄 ⊨ T] :
    IsNSOP1In L 𝕄 :=
  ⟨fun m n φ h => hT m n φ h.hasSOPOne⟩

/-- If no formula has SOP₁, then this is also true for formulas whose variables are indexed by
arbitrary finite types. -/
theorem IsNSOP1In.not_hasSOPOneIn_of_finite [IsNSOP1In L 𝕄] [Finite α] [Finite β]
    (φ : L.Formula (α ⊕ β)) : ¬ φ.HasSOPOneIn 𝕄 := by
  rintro ⟨b, hpath, hsplit⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin β
  have key (a : Fin m → 𝕄) (c : β → 𝕄) :
      (φ.relabel (Sum.map e f)).Realize (Sum.elim a (c ∘ f.symm)) ↔
        φ.Realize (Sum.elim (a ∘ e) c) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc, f.symm_comp_self,
      Function.comp_id]
  refine not_hasSOPOneIn m n (φ.relabel (Sum.map e f)) ⟨fun s => b s ∘ f.symm, fun s => ?_,
    fun s t hst => ?_⟩
  · obtain ⟨a, ha⟩ := hpath s
    refine ⟨a ∘ e.symm, fun t ht => (key _ _).2 ?_⟩
    rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    exact ha t ht
  · rintro ⟨a, ha, ha'⟩
    exact hsplit s t hst ⟨a ∘ e, (key _ _).1 ha, (key _ _).1 ha'⟩

/-! ### Trees of conjugate tuples -/

/-- **The tree of an array of pairs.** Let `dᵢ`, `eᵢ`, `e'ᵢ`, for `i < N`, be tuples such that `eᵢ`
and `e'ᵢ` are conjugate over all `dⱼ`, `eⱼ`, `e'ⱼ` with `j < i`. Then there are tuples `Dₛ`, `Eₛ`
for the sequences `s` of zeros and ones of length less than `N` with the following properties.
* For each `s` some automorphism maps `dᵢ` to `D_t` and `eᵢ` to `E_t` for all `i ≤ length s`, where
  `t` is the initial segment of `s` of length `i`.
* If `t` extends `s0`, then for some numbers `j ≤ i < N` some automorphism maps `dᵢ` to `D_t` and
  `e'ⱼ` to `E_{s1}`. -/
theorem exists_tree_of_conjOver {N : ℕ} {d : ℕ → α → 𝕄} {e e' : ℕ → β → 𝕄}
    (h : ∀ i < N, L.ConjOver (entries d (Iio i) ∪ entries e (Iio i) ∪ entries e' (Iio i))
      (e i) (e' i)) :
    ∃ (D : List Bool → α → 𝕄) (E : List Bool → β → 𝕄),
      (∀ s : List Bool, s.length < N → ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i ≤ s.length,
        σ ∘ d i = D (s.take i) ∧ σ ∘ e i = E (s.take i)) ∧
      ∀ s t : List Bool, t.length < N → s ++ [false] <+: t →
        ∃ (σ : 𝕄 ≃[L] 𝕄) (i j : ℕ), j ≤ i ∧ i < N ∧ σ ∘ d i = D t ∧ σ ∘ e' j = E (s ++ [true]) := by
  -- By induction on `l` we construct such a tree of height `l` for the tuples with the numbers
  -- `m, m + 1, …, N - 1`, where `m + l = N`. The automorphisms that belong to the sequences `s` fix
  -- the earlier tuples and `e'ₘ`.
  have key (l m : ℕ) (hm : m + l = N) : ∃ (D : List Bool → α → 𝕄) (E : List Bool → β → 𝕄),
      (∀ s : List Bool, s.length < l → ∃ σ : 𝕄 ≃[L] 𝕄,
        σ.Fixes (entries d (Iio m) ∪ entries e (Iio m) ∪ entries e' (Iic m)) ∧ ∀ i ≤ s.length,
          σ ∘ d (m + i) = D (s.take i) ∧ σ ∘ e (m + i) = E (s.take i)) ∧
      (0 < l → E [] = e m) ∧
      ∀ s t : List Bool, t.length < l → s ++ [false] <+: t →
        ∃ (σ : 𝕄 ≃[L] 𝕄) (i j : ℕ), j ≤ i ∧ i < N ∧ σ ∘ d i = D t ∧ σ ∘ e' j = E (s ++ [true]) := by
    induction l generalizing m with
    | zero => exact ⟨fun _ => d 0, fun _ => e 0, by simp, by simp, by simp⟩
    | succ l ih =>
      obtain ⟨D, E, hpath, hroot, hsplit⟩ := ih (m + 1) (by omega)
      -- the automorphism that maps the old tree to the second subtree of the new tree
      obtain ⟨τ, hτ, hτe⟩ : ∃ τ : 𝕄 ≃[L] 𝕄,
          τ.Fixes (entries d (Iio (m + 1)) ∪ entries e (Iio (m + 1)) ∪ entries e' (Iio (m + 1))) ∧
            (0 < l → τ ∘ e (m + 1) = e' (m + 1)) := by
        by_cases hl : 0 < l
        · obtain ⟨τ, hτ, hτe⟩ := h (m + 1) (by omega)
          exact ⟨τ, hτ, fun _ => hτe⟩
        · exact ⟨.refl L 𝕄, .refl _, fun h => absurd h hl⟩
      have hsub : entries d (Iio m) ∪ entries e (Iio m) ∪ entries e' (Iic m) ⊆
          entries d (Iio (m + 1)) ∪ entries e (Iio (m + 1)) ∪ entries e' (Iio (m + 1)) :=
        union_subset_union (union_subset_union (entries_mono (Iio_subset_Iio m.le_succ))
          (entries_mono (Iio_subset_Iio m.le_succ))) (entries_mono fun _ => Nat.lt_succ_of_le)
      have hsub' : entries d (Iio (m + 1)) ∪ entries e (Iio (m + 1)) ∪ entries e' (Iio (m + 1)) ⊆
          entries d (Iio (m + 1)) ∪ entries e (Iio (m + 1)) ∪ entries e' (Iic (m + 1)) :=
        union_subset_union_right _ (entries_mono Iio_subset_Iic_self)
      have hfix {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes
          (entries d (Iio (m + 1)) ∪ entries e (Iio (m + 1)) ∪ entries e' (Iio (m + 1)))) :
          σ ∘ d m = d m ∧ σ ∘ e m = e m :=
        ⟨hσ.comp_eq fun k => .inl (.inl (apply_mem_entries m.lt_succ_self k)),
          hσ.comp_eq fun k => .inl (.inr (apply_mem_entries m.lt_succ_self k))⟩
      let D' : List Bool → α → 𝕄 := fun s => match s with
        | [] => d m
        | false :: s => D s
        | true :: s => τ ∘ D s
      let E' : List Bool → β → 𝕄 := fun s => match s with
        | [] => e m
        | false :: s => E s
        | true :: s => τ ∘ E s
      refine ⟨D', E', fun s hs => ?_, fun _ => rfl, fun s t ht hst => ?_⟩
      · rcases s with _ | ⟨b, s⟩
        · refine ⟨.refl L 𝕄, .refl _, fun i hi => ?_⟩
          obtain rfl : i = 0 := by simpa using hi
          exact ⟨rfl, rfl⟩
        · obtain ⟨σ, hσ, hσs⟩ := hpath s (by simpa using hs)
          have hσ' := hσ.mono hsub'
          cases b with
          | false =>
            refine ⟨σ, hσ'.mono hsub, fun i hi => ?_⟩
            rcases i with _ | i
            · exact hfix hσ'
            · rw [← Nat.succ_add_eq_add_succ]
              exact hσs i (by simpa using hi)
          | true =>
            refine ⟨τ.comp σ, (hτ.comp hσ').mono hsub, fun i hi => ?_⟩
            rcases i with _ | i
            · exact hfix (hτ.comp hσ')
            · rw [← Nat.succ_add_eq_add_succ]
              have := hσs i (by simpa using hi)
              exact ⟨congrArg (τ ∘ ·) this.1, congrArg (τ ∘ ·) this.2⟩
      · rcases s with _ | ⟨b, s⟩
        · -- `t` belongs to the first subtree, and `s1` is the root of the second subtree
          obtain ⟨r, rfl⟩ := hst
          have hr : r.length < l := by simpa using ht
          obtain ⟨σ, hσ, hσr⟩ := hpath r hr
          refine ⟨σ, m + 1 + r.length, m + 1, by omega, by omega, ?_, ?_⟩
          · have := (hσr r.length le_rfl).1
            rwa [List.take_length] at this
          · rw [hσ.comp_eq fun k => .inr (apply_mem_entries self_mem_Iic k), ← hτe (by omega),
              ← hroot (by omega)]
            rfl
        · rcases t with _ | ⟨b', t⟩
          · simp at hst
          · obtain ⟨rfl, hst'⟩ := List.cons_prefix_cons.1 hst
            obtain ⟨σ, i, j, hji, hi, h₁, h₂⟩ := hsplit s t (by simpa using ht) hst'
            cases b with
            | false => exact ⟨σ, i, j, hji, hi, h₁, h₂⟩
            | true =>
              exact ⟨τ.comp σ, i, j, hji, hi, congrArg (τ ∘ ·) h₁, congrArg (τ ∘ ·) h₂⟩
  obtain ⟨D, E, h₁, -, h₂⟩ := key N 0 (Nat.zero_add N)
  refine ⟨D, E, fun s hs => ?_, h₂⟩
  obtain ⟨σ, -, hσ⟩ := h₁ s hs
  exact ⟨σ, by simpa using hσ⟩

/-! ### Arrays of pairs -/

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- **Arrays of pairs**, for formulas whose variables are indexed by arbitrary finite types. See
`FirstOrder.Language.exists_not_pairArray`. -/
theorem exists_not_pairArray_of_finite [IsNSOP1In L 𝕄] [Finite α] [Finite β] [Finite γ]
    (χ₁ : L.Formula (α ⊕ β)) (χ₂ : L.Formula (α ⊕ γ)) :
    ∃ N : ℕ, ∀ (d : ℕ → β → 𝕄) (e e' : ℕ → γ → 𝕄),
      (∀ i < N, L.ConjOver (entries d (Iio i) ∪ entries e (Iio i) ∪ entries e' (Iio i))
        (e i) (e' i)) →
      (∃ a, ∀ i < N, χ₁.Realize (Sum.elim a (d i)) ∧ χ₂.Realize (Sum.elim a (e i))) →
      ∃ i < N, ∃ j ≤ i, ∃ a, χ₁.Realize (Sum.elim a (d i)) ∧ χ₂.Realize (Sum.elim a (e' j)) := by
  by_contra! H
  -- We show that the formula `χ₁(x; y) ∧ χ₂(x; z)` has the property SOP₁.
  let χ : L.Formula (α ⊕ (β ⊕ γ)) := χ₁.relabel (Sum.map id .inl) ⊓ χ₂.relabel (Sum.map id .inr)
  have hχ (a : α → 𝕄) (y : β → 𝕄) (z : γ → 𝕄) : χ.Realize (Sum.elim a (Sum.elim y z)) ↔
      χ₁.Realize (Sum.elim a y) ∧ χ₂.Realize (Sum.elim a z) := by
    simp only [χ, Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_map,
      Function.comp_id, Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine IsNSOP1In.not_hasSOPOneIn_of_finite (𝕄 := 𝕄) χ
    ((BigMonster.isSaturated (L := L)).hasSOPOneIn_of_forall_nat RegularUncountable.aleph0_lt
      (lift_mk_lt_of_finite RegularUncountable.aleph0_lt.le) fun N => ?_)
  obtain ⟨d, e, e', hconj, ⟨a, ha⟩, hinc⟩ := H N
  obtain ⟨D, E, hpath, hsplit⟩ := exists_tree_of_conjOver hconj
  refine ⟨fun s => Sum.elim (D s) (E s), fun s hs => ?_, fun s t ht hst => ?_⟩
  · obtain ⟨σ, hσ⟩ := hpath s hs
    refine ⟨σ ∘ a, fun t hts => (hχ _ _ _).2 ?_⟩
    obtain ⟨h₁, h₂⟩ := hσ t.length hts.length_le
    obtain ⟨h₃, h₄⟩ := ha t.length (hts.length_le.trans_lt hs)
    rw [← List.prefix_iff_eq_take.1 hts] at h₁ h₂
    rw [← h₁, ← h₂, ← Sum.comp_elim, ← Sum.comp_elim]
    exact ⟨(σ.sameType _ χ₁).1 h₃, (σ.sameType _ χ₂).1 h₄⟩
  · rintro ⟨a', ha₁, ha₂⟩
    obtain ⟨σ, i, j, hji, hi, h₁, h₂⟩ := hsplit s t ht hst
    have h₃ := ((hχ _ _ _).1 ha₁).1
    have h₄ := ((hχ _ _ _).1 ha₂).2
    rw [← h₁, ← σ.comp_symm_comp a', ← Sum.comp_elim] at h₃
    rw [← h₂, ← σ.comp_symm_comp a', ← Sum.comp_elim] at h₄
    exact hinc i hi j hji _ ((σ.sameType _ χ₁).2 h₃) ((σ.sameType _ χ₂).2 h₄)

/-- **Arrays of pairs.** If no formula has SOP₁, then the following tuples `dᵢ`, `eᵢ`, `e'ᵢ`, for
`i < N`, do not exist for all numbers `N`:
* the tuples `eᵢ` and `e'ᵢ` have the same type over all `dⱼ`, `eⱼ`, `e'ⱼ` with `j < i`;
* some tuple satisfies all formulas `χ₁(x; dᵢ)` and `χ₂(x; eᵢ)`;
* the formulas `χ₁(x; dᵢ)` and `χ₂(x; e'ⱼ)` are inconsistent for `j ≤ i`.

Otherwise the formula `χ₁(x; y) ∧ χ₂(x; z)` would have SOP₁. -/
theorem exists_not_pairArray [IsNSOP1In L 𝕄] {n m₁ m₂ : ℕ} (χ₁ : L.Formula (Fin n ⊕ Fin m₁))
    (χ₂ : L.Formula (Fin n ⊕ Fin m₂)) :
    ∃ N : ℕ, ∀ (d : ℕ → Fin m₁ → 𝕄) (e e' : ℕ → Fin m₂ → 𝕄),
      (∀ i < N, L.ConjOver (entries d (Iio i) ∪ entries e (Iio i) ∪ entries e' (Iio i))
        (e i) (e' i)) →
      (∃ a, ∀ i < N, χ₁.Realize (Sum.elim a (d i)) ∧ χ₂.Realize (Sum.elim a (e i))) →
      ∃ i < N, ∃ j ≤ i, ∃ a, χ₁.Realize (Sum.elim a (d i)) ∧ χ₂.Realize (Sum.elim a (e' j)) :=
  exists_not_pairArray_of_finite χ₁ χ₂

/-! ### Arrays with `k`-inconsistent rows -/

/-- **Arrays with `k`-inconsistent rows**, for complete types. If no formula has SOP₁, then the
following tuples `cᵢ`, `dᵢ`, for `i < N`, do not exist for all numbers `N`:
* `cᵢ` and `dᵢ` have the same type over all `cⱼ`, `dⱼ` with `j < i`;
* some tuple satisfies all formulas `φ(x; cᵢ)`;
* no tuple satisfies `k` of the formulas `φ(x; dᵢ)`. -/
theorem exists_not_kArray_of_conjOver [IsNSOP1In L 𝕄] [Finite α] [Finite β] (φ : L.Formula (α ⊕ β))
    (k : ℕ) :
    ∃ N : ℕ, ∀ c d : ℕ → β → 𝕄,
      (∀ i < N, L.ConjOver (entries c (Iio i) ∪ entries d (Iio i)) (c i) (d i)) →
      (∃ a, ∀ i < N, φ.Realize (Sum.elim a (c i))) →
      ∃ s : Finset ℕ, (∀ i ∈ s, i < N) ∧ s.card = k ∧
        ∃ a, ∀ i ∈ s, φ.Realize (Sum.elim a (d i)) := by
  by_contra! H
  -- We show by induction on `r` that there are such arrays of any length for which the formulas
  -- `φ(x; d₀), …, φ(x; dᵣ₋₁), φ(x; cᵣ), φ(x; cᵣ₊₁), …` have a common solution.
  have key (r : ℕ) : ∀ N : ℕ, ∃ c d : ℕ → β → 𝕄,
      (∀ i < N, L.ConjOver (entries c (Iio i) ∪ entries d (Iio i)) (c i) (d i)) ∧
      (∀ s : Finset ℕ, (∀ i ∈ s, i < N) → s.card = k →
        ¬ ∃ a, ∀ i ∈ s, φ.Realize (Sum.elim a (d i))) ∧
      ∃ a, ∀ i < N, φ.Realize (Sum.elim a (if i < r then d i else c i)) := by
    induction r with
    | zero =>
      intro N
      obtain ⟨c, d, h₁, h₂, h₃⟩ := H N
      refine ⟨c, d, h₁, fun s hs hk ⟨a, ha⟩ => ?_, by simpa using h₂⟩
      obtain ⟨i, hi, hi'⟩ := h₃ s hs hk a
      exact hi' (ha i hi)
    | succ r ih =>
      -- Suppose that there is no such array of length `M` for `r + 1`.
      by_contra hM
      obtain ⟨M, hM⟩ := not_forall.1 hM
      -- the formula `φ(x; y₀) ∧ … ∧ φ(x; y_{M-1})`
      let χ : L.Formula (α ⊕ Fin M × β) :=
        Formula.iInf fun l => φ.relabel (Sum.map id fun y => (l, y))
      have hχ (a : α → 𝕄) (w : ℕ → β → 𝕄) : χ.Realize (Sum.elim a fun x => w x.1 x.2) ↔
          ∀ l < M, φ.Realize (Sum.elim a (w l)) := by
        simp only [χ, Formula.realize_iInf, Formula.realize_relabel, Sum.elim_comp_map,
          Function.comp_id, Fin.forall_iff]
        rfl
      obtain ⟨N, hN⟩ := exists_not_pairArray_of_finite (𝕄 := 𝕄) χ φ
      -- We take a long array for `r`. After the first `r` indices we divide it into `N` blocks of
      -- length `M + 1`. The block number `i` starts with the index `r + i * (M + 1)`.
      have hblock {i j : ℕ} (hij : i < j) : i * (M + 1) + M < j * (M + 1) := by
        have := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt hij)
        rw [Nat.succ_mul] at this
        omega
      obtain ⟨c, d, hconj, hinc, a, ha⟩ := ih (r + N * (M + 1))
      -- the tuples `d₀, …, dᵣ₋₁`, followed by the tuples `c_l` for the indices `l` in the block `i`
      let D (i l : ℕ) : β → 𝕄 := if l < r then d l else c (l + i * (M + 1))
      have hD {i l : ℕ} (hl : l < r) : D i l = d l := ite_eq_left hl
      have hD' {i l : ℕ} (hl : ¬ l < r) : D i l = c (l + i * (M + 1)) := ite_eq_right hl
      obtain ⟨i, hi, j, hji, b, hb₁, hb₂⟩ := hN (fun i x => D i x.1 x.2)
        (fun i => c (r + i * (M + 1))) (fun i => d (r + i * (M + 1)))
        (fun i hi => (hconj _ (by have := hblock hi; omega)).mono <| by
          rintro x ((⟨j, hj, ⟨l, y⟩, rfl⟩ | ⟨j, hj, y, rfl⟩) | ⟨j, hj, y, rfl⟩)
          all_goals have := hblock hj
          · have := l.2
            change D j l y ∈ _
            by_cases hl : l < r
            · rw [hD hl]
              exact .inr ⟨l, mem_Iio.2 (by omega), y, rfl⟩
            · rw [hD' hl]
              exact .inl ⟨l + j * (M + 1), mem_Iio.2 (by omega), y, rfl⟩
          · exact .inl ⟨r + j * (M + 1), mem_Iio.2 (by omega), y, rfl⟩
          · exact .inr ⟨r + j * (M + 1), mem_Iio.2 (by omega), y, rfl⟩)
        ⟨a, fun i hi => by
          have := hblock hi
          refine ⟨(hχ a (D i)).2 fun l hl => ?_, ?_⟩
          · by_cases hlr : l < r
            · have := ha l (by omega)
              rwa [ite_eq_left hlr, ← hD hlr] at this
            · have := ha (l + i * (M + 1)) (by omega)
              rwa [ite_eq_right (by omega), ← hD' hlr] at this
          · have := ha (r + i * (M + 1)) (by omega)
            rwa [ite_eq_right (by omega)] at this⟩
      have hb₁ := (hχ b (D i)).1 hb₁
      -- So `b` is a common solution of the formulas `φ(x; d₀), …, φ(x; dᵣ₋₁)`, of the formula
      -- `φ(x; d_l)` for the first index `l` in the block `j`, and of the formulas `φ(x; c_l)` for
      -- the later indices `l` in the block `i`. We number these indices in increasing order: `g l`
      -- is the index with the number `l`. This gives an array of length `M` for `r + 1`.
      let f (l : ℕ) : ℕ := if l < r then 0 else if l = r then j else i
      have hf : Monotone f := monotone_nat_of_le_succ fun l => by
        simp only [f]
        split_ifs <;> omega
      have hfi (l : ℕ) : f l ≤ i := by
        simp only [f]
        split_ifs <;> omega
      let g (l : ℕ) : ℕ := l + f l * (M + 1)
      have hg : StrictMono g := strictMono_id.add_monotone (hf.mul_const' _)
      have hgN {l : ℕ} (hl : l < M) : g l < r + N * (M + 1) := by
        have := Nat.mul_le_mul_right (M + 1) (hfi l)
        have := hblock hi
        simp only [g]
        omega
      refine hM ⟨c ∘ g, d ∘ g, fun l hl => (hconj (g l) (hgN hl)).mono ?_,
        fun s hs hk ⟨b, hb⟩ => hinc (s.image g) ?_ ?_ ⟨b, by simpa using hb⟩, b, fun l hl => ?_⟩
      · rintro x (⟨l', hl', y, rfl⟩ | ⟨l', hl', y, rfl⟩)
        · exact .inl ⟨g l', hg hl', y, rfl⟩
        · exact .inr ⟨g l', hg hl', y, rfl⟩
      · simpa using fun l hl => hgN (hs l hl)
      · rw [Finset.card_image_of_injective _ hg.injective, hk]
      · rcases lt_trichotomy l r with hl' | rfl | hl'
        · have hgl : g l = l := by simp [g, f, hl']
          rw [ite_eq_left (by omega), Function.comp_apply, hgl, ← hD hl']
          exact hb₁ l hl
        · have hgl : g l = l + j * (M + 1) := by simp [g, f]
          rw [ite_eq_left (by omega), Function.comp_apply, hgl]
          exact hb₂
        · have hgl : g l = l + i * (M + 1) := by simp [g, f, hl'.not_gt, hl'.ne']
          rw [ite_eq_right (by omega), Function.comp_apply, hgl, ← hD' hl'.not_gt]
          exact hb₁ l hl
  -- for `r = k` this is absurd
  obtain ⟨c, d, -, hinc, a, ha⟩ := key k k
  refine hinc (Finset.range k) (fun i => Finset.mem_range.1) (Finset.card_range k)
    ⟨a, fun i hi => ?_⟩
  have := ha i (Finset.mem_range.1 hi)
  rwa [ite_eq_left (Finset.mem_range.1 hi)] at this

/-- **Arrays with `k`-inconsistent rows.** If no formula has SOP₁, then there are no arrays of the
following kind for all numbers `N` and all finite sets `Δᵢ` of formulas: tuples `cᵢ`, `dᵢ` for
`i < N` such that
* `cᵢ` and `dᵢ` satisfy the same formulas from `Δᵢ` with the parameters `cⱼ`, `dⱼ` for `j < i`;
* some tuple satisfies all formulas `φ(x; cᵢ)`;
* no tuple satisfies `k` of the formulas `φ(x; dᵢ)`. -/
theorem exists_not_kArray [IsNSOP1In L 𝕄] {n m : ℕ} (φ : L.Formula (Fin n ⊕ Fin m)) (k : ℕ) :
    ∃ (N : ℕ) (Δ : ∀ i : ℕ, Finset (L.Formula (Fin m ⊕ (Fin i × (Fin m ⊕ Fin m))))),
      ∀ c d : ℕ → Fin m → 𝕄,
        (∀ i < N, ∀ ψ ∈ Δ i,
          (ψ.Realize (Sum.elim (c i) fun p => Sum.elim (c p.1) (d p.1) p.2) ↔
            ψ.Realize (Sum.elim (d i) fun p => Sum.elim (c p.1) (d p.1) p.2))) →
        (∃ a, ∀ i < N, φ.Realize (Sum.elim a (c i))) →
        ∃ s : Finset ℕ, (∀ i ∈ s, i < N) ∧ s.card = k ∧
          ∃ a, ∀ i ∈ s, φ.Realize (Sum.elim a (d i)) := by
  classical
  obtain ⟨N, hN⟩ := exists_not_kArray_of_conjOver (𝕄 := 𝕄) φ k
  refine ⟨N, ?_⟩
  by_contra! H
  -- By compactness we find an array of length `N` such that `cᵢ` and `dᵢ` satisfy the same formulas
  -- `ψ` for all `ψ`. The variables are the pairs `(i, inl y)` for the entries of `cᵢ` and the pairs
  -- `(i, inr y)` for the entries of `dᵢ`.
  obtain ⟨z, hz⟩ := (BigMonster.isSaturated (L := L)).exists_forall_exists_realize_iff
    RegularUncountable.aleph0_lt.le (J := ℕ × (Fin m ⊕ Fin m))
    (lift_mk_lt_of_countable RegularUncountable.aleph0_lt)
    (I := ∀ i : ℕ, Finset (L.Formula (Fin m ⊕ (Fin i × (Fin m ⊕ Fin m)))))
    (P := fun Δ z =>
      (∀ i < N, ∀ ψ ∈ Δ i,
        (ψ.Realize (Sum.elim (fun y => z (i, .inl y)) fun p => z (p.1, p.2)) ↔
          ψ.Realize (Sum.elim (fun y => z (i, .inr y)) fun p => z (p.1, p.2)))) ∧
      (∃ a, ∀ i < N, φ.Realize (Sum.elim a fun y => z (i, .inl y))) ∧
      ∀ s : Finset ℕ, (∀ i ∈ s, i < N) → s.card = k →
        ¬ ∃ a, ∀ i ∈ s, φ.Realize (Sum.elim a fun y => z (i, .inr y)))
    (fun Δ Δ' hΔ z hz => ⟨fun i hi ψ hψ => hz.1 i hi ψ ((show ∀ i, Δ i ⊆ Δ' i from hΔ) i hψ), hz.2⟩)
    fun Δ => by
      obtain ⟨c, d, h₁, h₂, h₃⟩ := H Δ
      refine ⟨fun p => Sum.elim (c p.1) (d p.1) p.2, h₁, h₂, ?_⟩
      rintro s hs hk ⟨a, ha⟩
      obtain ⟨i, hi, hi'⟩ := h₃ s hs hk a
      exact hi' (ha i hi)
  obtain ⟨c, d, rfl⟩ : ∃ c d : ℕ → Fin m → 𝕄, z = fun p => Sum.elim (c p.1) (d p.1) p.2 :=
    ⟨fun i y => z (i, .inl y), fun i y => z (i, .inr y),
      funext fun ⟨i, y⟩ => by rcases y with y | y <;> rfl⟩
  have hconj (i : ℕ) (hi : i < N) :
      L.ConjOver (entries c (Iio i) ∪ entries d (Iio i)) (c i) (d i) := by
    refine conjOver_iff_sameTypeOver.2 (SameTypeOver.mono (sameTypeOver_range_iff
      (c := fun p : Fin i × (Fin m ⊕ Fin m) => Sum.elim (c p.1) (d p.1) p.2).2 fun ψ => ?_) ?_)
    · -- the truth value of the formula `ψ(cᵢ; …) ↔ ψ(dᵢ; …)`
      obtain ⟨y, hy, hzy⟩ := hz (Function.update (fun _ => ∅) i {ψ})
        ((ψ.relabel (Sum.elim (fun y => (i, .inl y)) fun p => ((p.1 : ℕ), p.2))).iff
          (ψ.relabel (Sum.elim (fun y => (i, .inr y)) fun p => ((p.1 : ℕ), p.2))))
      simp only [Formula.realize_iff, Formula.realize_relabel, Sum.comp_elim] at hzy
      exact hzy.2 (hy.1 i hi ψ (by simp))
    · rintro x (⟨j, hj, y, rfl⟩ | ⟨j, hj, y, rfl⟩)
      · exact ⟨(⟨j, hj⟩, .inl y), rfl⟩
      · exact ⟨(⟨j, hj⟩, .inr y), rfl⟩
  obtain ⟨y, hy, hzy⟩ := exists_and_exists_forall_realize_iff (hz fun _ => ∅) φ
    fun (i : Fin N) y => ((i : ℕ), Sum.inl y)
  obtain ⟨a, ha⟩ := hy.2.1
  obtain ⟨a, ha⟩ := hzy.2 ⟨a, fun i => ha i i.2⟩
  obtain ⟨s, hs, hk, b, hb⟩ := hN c d hconj ⟨a, fun i hi => ha ⟨i, hi⟩⟩
  obtain ⟨y, hy, hzy⟩ := exists_and_exists_forall_realize_iff (hz fun _ => ∅) φ
    fun (i : s) y => ((i : ℕ), Sum.inr y)
  obtain ⟨b, hb⟩ := hzy.1 ⟨b, fun i => hb i i.2⟩
  exact hy.2.2 s hs hk ⟨b, fun i hi => hb ⟨i, hi⟩⟩

/-! ### Tuples that agree on finitely many formulas -/

section AgreeOn

variable {m : ℕ}

/-- The tuples `c` and `d` **agree on** the finite set `Δ` of formulas over the set `U`: they
satisfy the same formulas from `Δ` with parameters from `U`. -/
def AgreeOn (Δ : Finset (Σ s : ℕ, L.Formula (Fin m ⊕ Fin s))) (U : Set 𝕄)
    (c d : Fin m → 𝕄) : Prop :=
  ∀ ψ ∈ Δ, ∀ e : Fin ψ.1 → 𝕄, (∀ i, e i ∈ U) →
    (ψ.2.Realize (Sum.elim c e) ↔ ψ.2.Realize (Sum.elim d e))

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ]

variable {Δ Δ' : Finset (Σ s : ℕ, L.Formula (Fin m ⊕ Fin s))} {U U' : Set 𝕄} {c d : Fin m → 𝕄}

theorem AgreeOn.mono (h : AgreeOn Δ U c d) (hΔ : Δ' ⊆ Δ) (hU : U' ⊆ U) : AgreeOn Δ' U' c d :=
  fun ψ hψ e he => h ψ (hΔ hψ) e fun i => hU (he i)

theorem AgreeOn.image (h : AgreeOn Δ U c d) (σ : 𝕄 ≃[L] 𝕄) :
    AgreeOn Δ (σ '' U) (σ ∘ c) (σ ∘ d) := by
  intro ψ hψ e he
  choose e' he' hee' using he
  obtain rfl : σ ∘ e' = e := funext hee'
  rw [← Sum.comp_elim, ← Sum.comp_elim, ← σ.sameType _ ψ.2, ← σ.sameType _ ψ.2]
  exact h ψ hψ e' he'

/-- In an infinite sequence of tuples there are two that agree on a finite set of formulas over a
finite set. -/
theorem exists_lt_agreeOn (Δ : Finset (Σ s : ℕ, L.Formula (Fin m ⊕ Fin s))) (hU : U.Finite)
    (r : ℕ → Fin m → 𝕄) : ∃ j j', j < j' ∧ AgreeOn Δ U (r j) (r j') := by
  have := hU.to_subtype
  let code (j : ℕ) (x : Σ ψ : Δ, (Fin ψ.1.1 → U)) : Prop :=
    x.1.1.2.Realize (Sum.elim (r j) fun i => x.2 i)
  obtain ⟨j, j', hne, h⟩ := Finite.exists_ne_map_eq_of_infinite code
  have h' : AgreeOn Δ U (r j) (r j') := fun ψ hψ e he =>
    iff_of_eq (congr_fun h ⟨⟨ψ, hψ⟩, fun i => ⟨e i, he i⟩⟩)
  rcases hne.lt_or_gt with hj | hj
  · exact ⟨j, j', hj, h'⟩
  · exact ⟨j', j, hj, fun ψ hψ e he => (h' ψ hψ e he).symm⟩

end AgreeOn

/-- **Arrays with `k`-inconsistent rows**, in the form that is used for arrays that are constructed
from the last pair to the first one. There are a number `N` and a finite set `Δ` of formulas with
the following property. Let `cᵢ`, `dᵢ` be tuples for `i < N` such that `cᵢ` and `dᵢ` agree on `Δ`
over all `cⱼ`, `dⱼ` with `j < i`, and such that some tuple satisfies all formulas `φ(x; cᵢ)`. Then
there are numbers `g 0 > g 1 > … > g (k - 1)` smaller than `N` such that some tuple satisfies all
formulas `φ(x; dᵢ)` for `i = g 0, …, g (k - 1)`. -/
theorem exists_not_kArray_of_agreeOn [IsNSOP1In L 𝕄] {n m : ℕ} (φ : L.Formula (Fin n ⊕ Fin m))
    (k : ℕ) :
    ∃ (N : ℕ) (Δ : Finset (Σ s : ℕ, L.Formula (Fin m ⊕ Fin s))), ∀ c d : ℕ → Fin m → 𝕄,
      (∀ i < N, AgreeOn Δ (entries c (Iio i) ∪ entries d (Iio i)) (c i) (d i)) →
      (∃ a, ∀ i < N, φ.Realize (Sum.elim a (c i))) →
      ∃ g : ℕ → ℕ, (∀ i < k, g i < N) ∧ (∀ i j, i < j → j < k → g j < g i) ∧
        ∃ a, ∀ i < k, φ.Realize (Sum.elim a (d (g i))) := by
  classical
  obtain ⟨N, Δ, hN⟩ := exists_not_kArray (𝕄 := 𝕄) φ k
  -- the formulas in `Δᵢ`, with numbered parameter variables
  let q (i : ℕ) := Fintype.equivFin (Fin i × (Fin m ⊕ Fin m))
  refine ⟨N, (Finset.range N).biUnion fun i =>
    (Δ i).image fun ψ => ⟨_, ψ.relabel (Sum.map id (q i))⟩, fun c d hagree h => ?_⟩
  obtain ⟨t, htN, htk, a, ha⟩ := hN c d (fun i hi ψ hψ => by
    have := hagree i hi ⟨_, ψ.relabel (Sum.map id (q i))⟩
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, Finset.mem_image_of_mem _ hψ⟩)
      ((fun p => Sum.elim (c p.1) (d p.1) p.2) ∘ (q i).symm) fun j => by
        obtain ⟨p, hp⟩ : ∃ p, (q i).symm j = p := ⟨_, rfl⟩
        rw [Function.comp_apply, hp]
        rcases p with ⟨p, y | y⟩
        exacts [.inl ⟨p, p.2, y, rfl⟩, .inr ⟨p, p.2, y, rfl⟩]
    simpa [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc] using this) h
  -- the elements of `t` in decreasing order
  let g (i : ℕ) : ℕ := if hi : i < k then t.orderEmbOfFin htk (Fin.rev ⟨i, hi⟩) else 0
  have hgt (i : ℕ) (hi : i < k) : g i ∈ t := by
    simp only [g, dite_eq_left hi]
    exact t.orderEmbOfFin_mem htk _
  refine ⟨g, fun i hi => htN _ (hgt i hi), fun i j hij hj => ?_, a, fun i hi => ha _ (hgt i hi)⟩
  simp only [g, dite_eq_left hj, dite_eq_left (hij.trans hj)]
  simpa using hij

end FirstOrder.Language
