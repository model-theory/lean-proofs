module

public import Formalized.P0091.RandomOrder

/-!
# Random orders with one more point

Let `μ` be a random order on `M` and let `ν` be a random order on another set `N`. Suppose that a
finite subset `X` of `N` has a copy in `M`, and that the two random orders almost agree on `X`. We
want to add a new point to `M` that behaves as a given point `v` of `N`.

* `P0091.RandomOrder.exists_marginal`: a random order can be changed a little such that it has a
  prescribed restriction to a finite set.
* `P0091.Lin.exists_merge`: two linear orders with the same restriction to `P` have a common
  extension: the first one on all points other than `v`, and the second one on `P ∪ {v}`.
* `P0091.RandomOrder.exists_amalgam`: the same statement for random orders, where `P` is finite.
* `P0091.RandomOrder.exists_transport`: the random order `ν` can be transported from `X ∪ {v}` to
  the extension of `M` by one point, without any change of the random order on `M`. Besides convex
  combinations and pullbacks, this is the only statement on probabilities that is used for the
  extension of structures.
-/

@[expose] public section

namespace P0091

open Function Set

variable {M N : Type*}

/-- **Two linear orders with the same restriction to `P` have a common extension.** The order `r'`
agrees with `r` on all points other than `v`, and with `s` on `P ∪ {v}`. -/
theorem Lin.exists_merge (r s : Lin M) (P : Set M) {v : M} (hv : v ∉ P)
    (h : ∀ x ∈ P, ∀ y ∈ P, (r.lt x y ↔ s.lt x y)) :
    ∃ r' : Lin M, (∀ x y, x ≠ v → y ≠ v → (r'.lt x y ↔ r.lt x y)) ∧
      ∀ x y, (x = v ∨ x ∈ P) → (y = v ∨ y ∈ P) → (r'.lt x y ↔ s.lt x y) := by
  classical
  -- the points below `v`
  let D : Set M := {x | ∃ y ∈ P, s.lt y v ∧ (r.lt x y ∨ x = y)}
  have hD {x y : M} (hxy : r.lt x y) (hy : y ∈ D) : x ∈ D := by
    obtain ⟨z, hz, hzv, hyz | rfl⟩ := hy
    exacts [⟨z, hz, hzv, .inl (r.trans _ _ _ hxy hyz)⟩, ⟨y, hz, hzv, .inl hxy⟩]
  have hDP {x : M} (hx : x ∈ P) : x ∈ D ↔ s.lt x v := by
    refine ⟨?_, fun hxv => ⟨x, hx, hxv, .inr rfl⟩⟩
    rintro ⟨y, hy, hyv, hxy | rfl⟩
    exacts [s.trans _ _ _ ((h x hx y hy).1 hxy) hyv, hyv]
  let r' : Lin M :=
    { lt := fun x y => if x = v then y ≠ v ∧ y ∉ D else if y = v then x ∈ D else r.lt x y
      irrefl := fun x => by
        by_cases hx : x = v
        · simp [hx]
        · simpa [hx] using r.irrefl x
      trans := fun x y z => by
        by_cases hx : x = v <;> by_cases hy : y = v <;> by_cases hz : z = v <;>
          simp only [hx, hy, hz, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true,
            false_and, true_and, false_imp_iff, imp_true_iff]
        · exact fun h₁ h₂ => h₁ h₂
        · exact fun h₁ h₂ h₃ => h₁ (hD h₂ h₃)
        · exact fun h₁ h₂ => (r.total x z fun e => h₂ (e ▸ h₁)).resolve_right
            fun h₃ => h₂ (hD h₃ h₁)
        · exact hD
        · exact r.trans x y z
      total := fun x y hxy => by
        by_cases hx : x = v <;> by_cases hy : y = v
        · exact (hxy (hx.trans hy.symm)).elim
        · simp [hx, hy, (em (y ∈ D)).symm]
        · simp [hx, hy, em (x ∈ D)]
        · simpa [hx, hy] using r.total x y hxy }
  refine ⟨r', fun x y hx hy => by simp [r', hx, hy], fun x y hx hy => ?_⟩
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact iff_of_false (r'.irrefl _) (s.irrefl _)
  · have hyx : y ≠ x := fun e => hv (e ▸ hy)
    simp only [r', ite_true, ne_eq, hyx, not_false_eq_true, true_and, hDP hy]
    exact ⟨fun h' => (s.total x y hyx.symm).resolve_right h', s.asymm⟩
  · have hxy : x ≠ y := fun e => hv (e ▸ hx)
    simp only [r', ite_true, hxy, ite_false, hDP hx]
  · have hxv : x ≠ v := fun e => hv (e ▸ hx)
    have hyv : y ≠ v := fun e => hv (e ▸ hy)
    simp only [r', hxv, hyv, ite_false, h x hx y hy]

namespace RandomOrder

/-- **Prescribing the restriction to a finite set.** If the random orders `ν` and `ρ` almost agree
on the finite set `V`, then `ν` can be changed a little such that it agrees with `ρ` on `V`. -/
theorem exists_marginal (V : Finset M) (ν ρ : RandomOrder M) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ {l : ℕ} (a : Fin (l + 2) → M), (∀ i, a i ∈ V) → |ν.p a - ρ.p a| ≤ δ) :
    ∃ ν' : RandomOrder M,
      (∀ {l : ℕ} (a : Fin (l + 2) → M), (∀ i, a i ∈ V) → ν'.p a = ρ.p a) ∧
      ∀ {l : ℕ} (a : Fin (l + 2) → M), |ν'.p a - ν.p a| ≤ 2 ^ (V.card * V.card) * δ := by
  classical
  obtain ⟨ν', h₁, h₂⟩ := FinProb.exists_marginal (Lin.pattern ((↑) : V → M)) ν ρ
  refine ⟨ν', fun a ha => ?_, fun a => (h₂ _).trans ?_⟩
  · exact FinProb.preimage_congr h₁ {o | ∀ i j, i < j → o ⟨a i, ha i⟩ ⟨a j, ha j⟩}
  · refine (Finset.sum_le_sum fun o _ => (abs_sub_comm _ _).le.trans
      (ν.abs_pattern_sub_le ρ _ hδ (fun e => h _ fun i => (e i).2) o)).trans ?_
    simp [← pow_mul]

/-- **Amalgamation of random orders.** If the random orders `μ` and `ν` agree on the finite set `P`,
and `v` is not in `P`, then there is a random order that agrees with `μ` on all points other
than `v`, and with `ν` on `P ∪ {v}`. -/
theorem exists_amalgam (P : Finset M) {v : M} (hv : v ∉ P) (μ ν : RandomOrder M)
    (h : ∀ {l : ℕ} (a : Fin (l + 2) → M), (∀ i, a i ∈ P) → μ.p a = ν.p a) :
    ∃ μ' : RandomOrder M,
      (∀ {l : ℕ} (a : Fin (l + 2) → M), (∀ i, a i ≠ v) → μ'.p a = μ.p a) ∧
      ∀ {l : ℕ} (a : Fin (l + 2) → M), (∀ i, a i = v ∨ a i ∈ P) → μ'.p a = ν.p a := by
  classical
  let W := {x : M // x = v ∨ x ∈ P}
  have : Finite W := (Set.toFinite ({v} ∪ (P : Set M))).to_subtype
  have := Fintype.ofFinite W
  let f : Lin M → P → P → Prop := Lin.pattern ((↑) : P → M)
  let g : (W → W → Prop) → P → P → Prop := fun o x y => o ⟨x, .inr x.2⟩ ⟨y, .inr y.2⟩
  let w : FinProb (W → W → Prop) := FinProb.map ν (Lin.pattern ((↑) : W → M))
  obtain ⟨κ, h₁, h₂, h₃⟩ := FinProb.exists_fiberProduct f g μ w fun c =>
    pattern_congr μ ν _ _ (fun e => h _ fun i => (e i).2) c
  -- the second component is almost surely the restriction of a linear order
  have h₄ : κ {x | x.2 ∉ Set.range (Lin.pattern ((↑) : W → M))} = 0 := by
    refine (h₂ (Set.range (Lin.pattern ((↑) : W → M)))ᶜ).trans ?_
    have : Lin.pattern ((↑) : W → M) ⁻¹' (Set.range (Lin.pattern ((↑) : W → M)))ᶜ = ∅ := by
      rw [preimage_compl, preimage_range, compl_univ]
    exact (congrArg ν this).trans (FinProb.empty ν)
  have h₅ : κ ({x | f x.1 ≠ g x.2} ∪ {x | x.2 ∉ Set.range (Lin.pattern ((↑) : W → M))}) = 0 :=
    le_antisymm ((κ.map_sup_le _ _).trans (by rw [h₃, h₄, add_zero])) (κ.nonneg _)
  have hmerge (x : Lin M × (W → W → Prop)) : ∃ r' : Lin M,
      f x.1 = g x.2 → x.2 ∈ Set.range (Lin.pattern ((↑) : W → M)) →
      (∀ y z, y ≠ v → z ≠ v → (r'.lt y z ↔ x.1.lt y z)) ∧ Lin.pattern ((↑) : W → M) r' = x.2 := by
    by_cases hx : f x.1 = g x.2 ∧ x.2 ∈ Set.range (Lin.pattern ((↑) : W → M))
    · obtain ⟨hx, s, hs⟩ := hx
      obtain ⟨r', hr, hr'⟩ := x.1.exists_merge s P hv fun y hy z hz => by
        have := congrFun₂ hx ⟨y, hy⟩ ⟨z, hz⟩
        rw [← hs] at this
        exact this.to_iff
      refine ⟨r', fun _ _ => ⟨hr, ?_⟩⟩
      rw [← hs]
      funext y z
      exact propext (hr' y z y.2 z.2)
    · exact ⟨x.1, fun h h' => (hx ⟨h, h'⟩).elim⟩
  choose m hm using hmerge
  refine ⟨FinProb.map κ m, fun a ha => ?_, fun a ha => ?_⟩
  · refine (κ.congr_of_null h₅ (B := Prod.fst ⁻¹' {r | r.Chain a}) fun x hx => ?_).trans (h₁ _)
    rw [Set.mem_union, not_or] at hx
    have hx' := (hm x (not_not.1 hx.1) (not_not.1 hx.2)).1
    exact forall₃_congr fun i j _ => hx' _ _ (ha i) (ha j)
  · refine (κ.congr_of_null h₅ (B := Prod.snd ⁻¹' {o | ∀ i j, i < j → o ⟨a i, ha i⟩ ⟨a j, ha j⟩})
      fun x hx => ?_).trans (h₂ _)
    rw [Set.mem_union, not_or] at hx
    have hx' := (hm x (not_not.1 hx.1) (not_not.1 hx.2)).2
    exact forall₃_congr fun i j _ => (congrFun₂ hx' ⟨a i, ha i⟩ ⟨a j, ha j⟩).to_iff

/-- **Transport to one new point.** Let `ν` be a random order on `N`, and let `μ` be a random order
on `M`. Let `h` be an injective map from the finite subset `X` of `N` to `M`, such that `ν` and `μ`
almost agree on `X`, and let `v` be a point of `N` outside of `X`. We add a new point `none` to `M`
and extend `h` by `v ↦ none`. Then `μ` has an extension to the larger set that almost agrees with
`ν` on `X ∪ {v}`. -/
theorem exists_transport (ν : RandomOrder N) (μ : RandomOrder M) {X : Finset N} {v : N}
    (hv : v ∉ X) {h : N → M} (hX : Set.InjOn h X) {h' : N → Option M} (hv' : h' v = none)
    (hX' : ∀ u ∈ X, h' u = some (h u)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ {l : ℕ} (a : Fin (l + 2) → N), (∀ i, a i ∈ X) → |ν.p a - μ.p (h ∘ a)| ≤ δ) :
    ∃ μ' : RandomOrder (Option M),
      (∀ {l : ℕ} (a : Fin (l + 2) → M), μ'.p (some ∘ a) = μ.p a) ∧
      ∀ {l : ℕ} (a : Fin (l + 2) → N), (∀ i, a i = v ∨ a i ∈ X) →
        |μ'.p (h' ∘ a) - ν.p a| ≤ 2 ^ (X.card * X.card) * δ := by
  classical
  -- a map from the larger set to `N` that is inverse to `h'` on `X ∪ {v}`
  let π : Option M → N := fun m => if hm : ∃ u ∈ X, h' u = m then hm.choose else v
  have hπ {u : N} (hu : u = v ∨ u ∈ X) : π (h' u) = u := by
    rcases hu with rfl | hu
    · refine dite_eq_right ?_
      rintro ⟨z, hz, hz'⟩
      rw [hX' z hz, hv'] at hz'
      cases hz'
    · have hm : ∃ z ∈ X, h' z = h' u := ⟨u, hu, rfl⟩
      have hc := (hX' _ hm.choose_spec.1).symm.trans (hm.choose_spec.2.trans (hX' u hu))
      exact (dite_eq_left hm).trans (hX hm.choose_spec.1 hu (Option.some.inj hc))
  let π' : Option M → M := fun m => m.getD (h v)
  let P : Finset (Option M) := X.image h'
  have hP {m : Option M} (hm : m ∈ P) : π m ∈ X ∧ h' (π m) = m := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hm
    rw [hπ (.inr hu)]
    exact ⟨hu, rfl⟩
  have hcard : P.card = X.card := Finset.card_image_of_injOn fun u hu u' hu' e => by
    rw [← hπ (.inr hu), ← hπ (.inr hu'), e]
  have hnone : none ∉ P := fun hm => by
    have := hP hm
    rw [hX' _ this.1] at this
    cases this.2
  have hν {l : ℕ} (a : Fin (l + 2) → N) (ha : ∀ i, a i = v ∨ a i ∈ X) :
      (ν.comap π).p (h' ∘ a) = ν.p a := by
    rw [p_comap _ _ fun i j e => ?_]
    · exact congrArg ν.p (funext fun i => hπ (ha i))
    · rw [comp_apply, comp_apply, hπ (ha i), hπ (ha j)] at e
      exact congrArg h' e
  have hμ {l : ℕ} (a : Fin (l + 2) → M) : (μ.comap π').p (some ∘ a) = μ.p a :=
    p_comap _ _ fun i j e => congrArg some e
  obtain ⟨ν₁, h₁, h₂⟩ := exists_marginal P (ν.comap π) (μ.comap π') hδ fun a ha => by
    have h₃ : a = h' ∘ π ∘ a := funext fun i => (hP (ha i)).2.symm
    have h₄ : h' ∘ π ∘ a = some ∘ h ∘ π ∘ a := funext fun i => hX' _ (hP (ha i)).1
    rw [h₃, hν (π ∘ a) fun i => .inr (hP (ha i)).1, h₄, hμ]
    exact hd _ fun i => (hP (ha i)).1
  obtain ⟨μ', h₃, h₄⟩ := exists_amalgam P hnone (μ.comap π') ν₁ fun a ha => (h₁ a ha).symm
  refine ⟨μ', fun a => (h₃ _ fun i => Option.some_ne_none _).trans (hμ a), fun a ha => ?_⟩
  rw [h₄ _ fun i => ?_, ← hν a ha, ← hcard]
  · exact h₂ _
  · rcases ha i with hi | hi
    · exact .inl (by rw [comp_apply, hi, hv'])
    · exact .inr (Finset.mem_image_of_mem h' hi)

end RandomOrder

end P0091
