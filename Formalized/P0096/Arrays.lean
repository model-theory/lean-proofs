module

public import Formalized.P0096.StarClosed

/-!
# P0096: tensor powers of an ultrafilter, and a small substructure

This file replaces Lemma 7.2 of the paper on P0096 and the use of the theorem of Löwenheim and
Skolem in Section 7. The tuples `a_{l, i}` of the paper are germs of functions that depend only on
the `l`-th coordinate of a tuple `μ`, and the ultrafilter on the set of these tuples is a tensor
power.

## Main statements

* `P0096.tensor_coheir`: what is true of the coordinates `r < l` of almost all tuples is also true
  of constant coordinates.
* `P0096.tensor_congr`: the truth for almost all tuples depends only on the images of the
  ultrafilter under the coordinate functions.
* `P0096.exists_realize`: realisation of a type in an ultrapower.
* `P0096.starClosed_funField`: the germs of functions of a given map are an elementary substructure.
* `P0096.exists_small`: a small elementary substructure for the structure with predicates for some
  substructures. It is the range of a map whose domain does not depend on the ultrafilter.
-/

@[expose] public section

namespace P0096

open Filter

/-! ### Tensor powers -/

section Tensor

variable {Λ : Type} (W : Ultrafilter Λ)

/-- The `n`-th tensor power of an ultrafilter. A property holds for almost all tuples
`(μ 0, …, μ (n - 1))` if and only if for almost all `μ 0`, for almost all `μ 1`, and so on, it
holds. -/
def tensor : (n : ℕ) → Ultrafilter (Fin n → Λ)
  | 0 => pure Fin.elim0
  | n + 1 => W.bind fun x ↦ (tensor n).map (Fin.cons x)

variable {W}

theorem eventually_tensor_succ {n : ℕ} {p : (Fin (n + 1) → Λ) → Prop} :
    (∀ᶠ μ in tensor W (n + 1), p μ) ↔ ∀ᶠ x in W, ∀ᶠ μ in tensor W n, p (Fin.cons x μ) :=
  Iff.rfl

theorem eventually_tensor_apply {n : ℕ} (l : Fin n) {q : Λ → Prop} :
    (∀ᶠ μ : Fin n → Λ in tensor W n, q (μ l)) ↔ ∀ᶠ x in W, q x := by
  induction n with
  | zero => exact l.elim0
  | succ n ih =>
    rw [eventually_tensor_succ]
    refine Fin.cases ?_ (fun l ↦ ?_) l
    · simp
    · simp [ih l]

/-- Coheirs: a property of the `l`-th coordinate and of the coordinates `r < l` that holds for
almost all tuples also holds for almost all tuples if the coordinates `r < l` are replaced by
suitable constants. -/
theorem tensor_coheir [Nonempty Λ] {n : ℕ} (l : Fin n) {p : Λ → (Fin n → Λ) → Prop}
    (hp : ∀ x μ μ', (∀ r, r < l → μ r = μ' r) → p x μ → p x μ')
    (h : ∀ᶠ μ : Fin n → Λ in tensor W n, p (μ l) μ) :
    ∃ ν, ∀ᶠ μ : Fin n → Λ in tensor W n, p (μ l) ν := by
  induction n with
  | zero => exact l.elim0
  | succ n ih =>
    induction l using Fin.cases with
    | zero =>
      have x₀ : Λ := Classical.arbitrary Λ
      exact ⟨fun _ ↦ x₀, h.mono fun μ hμ ↦ hp _ _ _ (fun r hr ↦ absurd hr (Fin.not_lt_zero r)) hμ⟩
    | succ l =>
      rw [eventually_tensor_succ] at h
      obtain ⟨x₀, hx₀⟩ := h.exists
      obtain ⟨ν, hν⟩ := ih l (p := fun y μ ↦ p y (Fin.cons x₀ μ)) (fun x μ μ' hμ h1 ↦ by
        refine hp _ _ _ (fun r ↦ ?_) h1
        refine Fin.cases (fun _ ↦ rfl) (fun r hr ↦ ?_) r
        simpa using hμ r (Fin.succ_lt_succ_iff.1 hr)) (by simpa using hx₀)
      refine ⟨Fin.cons x₀ ν, ?_⟩
      rw [eventually_tensor_succ]
      refine Eventually.of_forall fun x ↦ ?_
      simpa using hν

/-- The truth for almost all tuples depends only on the images of the ultrafilter under the
functions on the coordinates. -/
theorem tensor_congr {Y : Type} {n : ℕ} {α α' : Fin n → Λ → Y}
    (h : ∀ l, W.map (α l) = W.map (α' l)) (p : (Fin n → Y) → Prop) :
    (∀ᶠ μ : Fin n → Λ in tensor W n, p fun l ↦ α l (μ l)) ↔
      ∀ᶠ μ : Fin n → Λ in tensor W n, p fun l ↦ α' l (μ l) := by
  induction n with
  | zero =>
    have h1 : ∀ μ : Fin 0 → Λ, (fun l ↦ α l (μ l)) = fun l ↦ α' l (μ l) := fun μ ↦
      funext fun l ↦ l.elim0
    simp only [h1]
  | succ n ih =>
    have h1 : ∀ (β : Fin (n + 1) → Λ → Y) (x : Λ) (μ : Fin n → Λ),
        (fun l ↦ β l ((Fin.cons x μ : Fin (n + 1) → Λ) l)) =
          Fin.cons (β 0 x) fun l ↦ β l.succ (μ l) := by
      intro β x μ
      funext l
      refine Fin.cases ?_ (fun l ↦ ?_) l <;> simp
    simp only [eventually_tensor_succ, h1]
    have h2 : ∀ x, (∀ᶠ μ : Fin n → Λ in tensor W n,
          p (Fin.cons (α 0 x) fun l ↦ α l.succ (μ l))) ↔
        ∀ᶠ μ : Fin n → Λ in tensor W n, p (Fin.cons (α 0 x) fun l ↦ α' l.succ (μ l)) := fun x ↦
      ih (fun l ↦ h l.succ) fun y ↦ p (Fin.cons (α 0 x) y)
    simp only [h2]
    let q : Y → Prop := fun y ↦ ∀ᶠ μ : Fin n → Λ in tensor W n,
      p (Fin.cons y fun l ↦ α' l.succ (μ l))
    change (∀ᶠ y in W.map (α 0), q y) ↔ ∀ᶠ y in W.map (α' 0), q y
    rw [h 0]

/-- An ultrafilter on the set of functions from `I` to `ℕ` for which almost all functions separate
two given elements. -/
theorem exists_separating (I : Type) :
    ∃ W : Ultrafilter (I → ℕ), ∀ i i', i ≠ i' → ∀ᶠ μ : I → ℕ in W, μ i ≠ μ i' := by
  classical
  let f : Finset I → I → ℕ := fun S i ↦ if h : i ∈ S then (S.equivFin ⟨i, h⟩ : ℕ) else 0
  refine ⟨(Ultrafilter.of atTop).map f, fun i i' hii ↦ ?_⟩
  have h1 : ∀ᶠ S : Finset I in atTop, ({i, i'} : Finset I) ≤ S := eventually_ge_atTop _
  refine (h1.filter_mono (Ultrafilter.of_le _)).mono fun S hS ↦ ?_
  have hi : i ∈ S := hS (by simp)
  have hi' : i' ∈ S := hS (by simp)
  have h2 : ∀ (i : I) (h : i ∈ S), f S i = (S.equivFin ⟨i, h⟩ : ℕ) := fun i h ↦ dite_eq_left h
  intro h3
  refine hii ?_
  change f S i = f S i' at h3
  rw [h2 i hi, h2 i' hi'] at h3
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext h3))

/-- If finitely many conditions on an element of `C` can be satisfied for almost all `μ`, then all
conditions are satisfied for almost all pairs, for a suitable ultrafilter on the set of pairs. -/
theorem exists_realize {C κ : Type} (q : κ → Λ → C → Prop)
    (h : ∀ S : Finset κ, ∀ᶠ μ in W, ∃ c, ∀ i ∈ S, q i μ c) :
    ∃ U : Ultrafilter (Λ × C), U.map Prod.fst = W ∧ ∀ i, ∀ᶠ x : Λ × C in U, q i x.1 x.2 := by
  classical
  obtain ⟨μ₀, c₀, -⟩ := (h ∅).exists
  have h1 : ∀ (S : Finset κ) (μ : Λ), ∃ c, (∃ c, ∀ i ∈ S, q i μ c) → ∀ i ∈ S, q i μ c := by
    intro S μ
    by_cases h2 : ∃ c, ∀ i ∈ S, q i μ c
    · exact ⟨h2.choose, fun _ ↦ h2.choose_spec⟩
    · exact ⟨c₀, fun h3 ↦ absurd h3 h2⟩
  choose c hc using h1
  let V : Ultrafilter (Finset κ) := Ultrafilter.of atTop
  let U : Ultrafilter (Λ × C) := V.bind fun S ↦ W.map fun μ ↦ (μ, c S μ)
  have hU : ∀ p : Λ × C → Prop, (∀ᶠ x in U, p x) ↔ ∀ᶠ S in V, ∀ᶠ μ in W, p (μ, c S μ) :=
    fun p ↦ Iff.rfl
  refine ⟨U, ?_, fun i ↦ ?_⟩
  · refine Ultrafilter.ext fun s ↦ ?_
    change (∀ᶠ x : Λ × C in U, x.1 ∈ s) ↔ ∀ᶠ μ in W, μ ∈ s
    rw [hU]
    simp
  · rw [hU]
    have h1 : ∀ᶠ S : Finset κ in atTop, ({i} : Finset κ) ≤ S := eventually_ge_atTop _
    refine (h1.filter_mono (Ultrafilter.of_le _)).mono fun S hS ↦ ?_
    exact (h S).mono fun μ hμ ↦ hc S μ hμ i (hS (Finset.mem_singleton_self i))

end Tensor

/-! ### Germs of functions of a given map -/

section FunField

variable {ι Ω : Type} [Field Ω] (U : Ultrafilter ι) (K : Subfield Ω) {β γ : Type}

/-- The field of the germs of all functions with values in `K` that factor through `π`. -/
def funField (π : ι → β) : Subfield (UP U Ω) where
  carrier := {x | ∃ g : β → Ω, (∀ b, g b ∈ K) ∧ germ U (fun i ↦ g (π i)) = x}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, fun b ↦ K.mul_mem (hf b) (hg b),
      map_mul (germ U) (fun i ↦ f (π i)) fun i ↦ g (π i)⟩
  one_mem' := ⟨1, fun _ ↦ K.one_mem, map_one (germ U)⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, fun b ↦ K.add_mem (hf b) (hg b),
      map_add (germ U) (fun i ↦ f (π i)) fun i ↦ g (π i)⟩
  zero_mem' := ⟨0, fun _ ↦ K.zero_mem, map_zero (germ U)⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, fun b ↦ K.neg_mem (hf b), map_neg (germ U) fun i ↦ f (π i)⟩
  inv_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun b ↦ (f b)⁻¹, fun b ↦ K.inv_mem (hf b), germ_inv fun i ↦ f (π i)⟩

variable {U K}

theorem mem_funField {π : ι → β} {x : UP U Ω} :
    x ∈ funField U K π ↔ ∃ g : β → Ω, (∀ b, g b ∈ K) ∧ germ U (fun i ↦ g (π i)) = x := Iff.rfl

theorem funField_le (π : ι → β) : funField U K π ≤ prodField U fun _ ↦ K := by
  rintro _ ⟨g, hg, rfl⟩
  exact germ_mem_prodField.2 (Eventually.of_forall fun i ↦ hg _)

theorem funField_comp_le (f : β → γ) (π : ι → β) :
    funField U K (fun i ↦ f (π i)) ≤ funField U K π := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨fun b ↦ g (f b), fun b ↦ hg _, rfl⟩

theorem map_cst_le_funField (π : ι → β) : K.map (cst U) ≤ funField U K π := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩

/-- The germs of the functions of a given map are closed under all functions. -/
theorem starClosed_funField {n : ℕ} (M : HField n Ω) (π : ι → β) :
    StarClosed M U (funField U M.K π) := by
  refine ⟨funField_le π, fun m f hf a ha ↦ ?_⟩
  choose g hg hga using ha
  refine ⟨fun b ↦ f fun j ↦ g j b, fun b ↦ hf _ fun j ↦ hg j b, ?_⟩
  have h1 : a = fun j ↦ germ U (fun i ↦ g j (π i)) := funext fun j ↦ (hga j).symm
  rw [h1, star_germ]

theorem eventually_congr_map {π π' : ι → β} (h : U.map π = U.map π') (p : β → Prop) :
    (∀ᶠ i in U, p (π i)) ↔ ∀ᶠ i in U, p (π' i) := by
  change (∀ᶠ b in U.map π, p b) ↔ ∀ᶠ b in U.map π', p b
  rw [h]

variable (Ω) in
/-- If two maps have the same image of the ultrafilter, then the germ of a function of the first map
can be mapped to the germ of the same function of the second map. -/
theorem exists_transport {π π' : ι → β} (h : U.map π = U.map π') :
    ∃ σ : UP U Ω → UP U Ω, ∀ g : β → Ω,
      σ (germ U fun i ↦ g (π i)) = germ U fun i ↦ g (π' i) := by
  classical
  let σ : UP U Ω → UP U Ω := fun x ↦
    if hx : ∃ g : β → Ω, germ U (fun i ↦ g (π i)) = x then germ U fun i ↦ hx.choose (π' i) else 0
  refine ⟨σ, fun g ↦ ?_⟩
  have hx : ∃ g' : β → Ω, germ U (fun i ↦ g' (π i)) = germ U fun i ↦ g (π i) := ⟨g, rfl⟩
  simp only [σ, hx, dite_true]
  refine germ_eq.2 ?_
  exact (eventually_congr_map h fun b ↦ hx.choose b = g b).1 (germ_eq.1 hx.choose_spec)

end FunField

/-! ### A small substructure -/

section Small

variable {ι Ω : Type} [Field Ω] {U : Ultrafilter ι} {n p : ℕ}

/-- Names for the elements of a small substructure: the elements are generated from `p` constants by
functions that give solutions of arbitrary relations, for which some of the entries have to belong
to one of `n` given substructures. -/
inductive Tm (n p : ℕ) (Ω : Type) : Type
  | var (j : Fin p) : Tm n p Ω
  | app (m s : ℕ) (sort : Fin s → Option (Fin n)) (R : (Fin m → Ω) → (Fin s → Ω) → Prop)
      (j : Fin s) (t : Fin m → Tm n p Ω) : Tm n p Ω

open Classical in
/-- The element that belongs to a name. -/
noncomputable def Tm.ev (𝓜 : Option (Fin n) → Set (UP U Ω)) (c : Fin p → UP U Ω) :
    Tm n p Ω → UP U Ω
  | var j => c j
  | app _ s sort R j t =>
    if h : ∃ v : Fin s → UP U Ω, (∀ j, v j ∈ 𝓜 (sort j)) ∧
      ∀ᶠ i in U, R (fun j ↦ rep (Tm.ev 𝓜 c (t j)) i) fun j ↦ rep (v j) i then h.choose j else 0

/-- There is a substructure `P` that contains given elements, such that every relation with
parameters in `P` that is satisfied by elements of the given substructures is satisfied by elements
of their intersections with `P`. The elements of `P` have names in a type that does not depend on
the ultrafilter. -/
theorem exists_small (K : Subfield Ω) (𝓜 : Option (Fin n) → Set (UP U Ω))
    (h0 : 𝓜 none = prodField U fun _ ↦ K) (h𝓜 : ∀ o, 𝓜 o ⊆ prodField U fun _ ↦ K)
    {c : Fin p → UP U Ω} (hc : ∀ j, c j ∈ prodField U fun _ ↦ K) :
    ∃ (P : Subfield (UP U Ω)) (ev : Tm n p Ω → UP U Ω), (P : Set (UP U Ω)) = Set.range ev ∧
      (∀ j, c j ∈ P) ∧ P ≤ (prodField U fun _ ↦ K) ∧
      ∀ (m s : ℕ) (sort : Fin s → Option (Fin n)) (R : (Fin m → Ω) → (Fin s → Ω) → Prop)
        (a : Fin m → UP U Ω) (v : Fin s → UP U Ω), (∀ j, a j ∈ P) → (∀ j, v j ∈ 𝓜 (sort j)) →
        (∀ᶠ i in U, R (fun j ↦ rep (a j) i) fun j ↦ rep (v j) i) →
        ∃ v' : Fin s → UP U Ω, (∀ j, v' j ∈ P ∧ v' j ∈ 𝓜 (sort j)) ∧
          ∀ᶠ i in U, R (fun j ↦ rep (a j) i) fun j ↦ rep (v' j) i := by
  let ev := Tm.ev 𝓜 c
  have key : ∀ (m s : ℕ) (sort : Fin s → Option (Fin n)) (R : (Fin m → Ω) → (Fin s → Ω) → Prop)
      (a : Fin m → UP U Ω) (v : Fin s → UP U Ω), (∀ j, a j ∈ Set.range ev) →
      (∀ j, v j ∈ 𝓜 (sort j)) → (∀ᶠ i in U, R (fun j ↦ rep (a j) i) fun j ↦ rep (v j) i) →
      ∃ v' : Fin s → UP U Ω, (∀ j, v' j ∈ Set.range ev ∧ v' j ∈ 𝓜 (sort j)) ∧
        ∀ᶠ i in U, R (fun j ↦ rep (a j) i) fun j ↦ rep (v' j) i := by
    intro m s sort R a v ha hv hR
    choose t ht using ha
    obtain rfl : (fun j ↦ ev (t j)) = a := funext ht
    have h1 : ∃ v : Fin s → UP U Ω, (∀ j, v j ∈ 𝓜 (sort j)) ∧
      ∀ᶠ i in U, R (fun j ↦ rep (ev (t j)) i) fun j ↦ rep (v j) i := ⟨v, hv, hR⟩
    refine ⟨h1.choose, fun j ↦ ⟨⟨Tm.app m s sort R j t, ?_⟩, h1.choose_spec.1 j⟩, h1.choose_spec.2⟩
    exact dite_eq_left h1
  have hK : ∀ x, ev x ∈ prodField U fun _ ↦ K := by
    intro x
    cases x with
    | var j => exact hc j
    | app m s sort R j t =>
      by_cases h1 : ∃ v : Fin s → UP U Ω, (∀ j, v j ∈ 𝓜 (sort j)) ∧
          ∀ᶠ i in U, R (fun j ↦ rep (ev (t j)) i) fun j ↦ rep (v j) i
      · have h2 : ev (Tm.app m s sort R j t) = h1.choose j := dite_eq_left h1
        rw [h2]
        exact h𝓜 _ (h1.choose_spec.1 j)
      · have h2 : ev (Tm.app m s sort R j t) = 0 := dite_eq_right h1
        rw [h2]
        exact Subfield.zero_mem _
  -- closure under functions
  have hfun : ∀ (m : ℕ) (f : (Fin m → Ω) → Ω) (a : Fin m → UP U Ω) (x : UP U Ω),
      (∀ j, a j ∈ Set.range ev) → x ∈ prodField U (fun _ ↦ K) →
      (∀ᶠ i in U, rep x i = f fun j ↦ rep (a j) i) → x ∈ Set.range ev := by
    intro m f a x ha hx h1
    obtain ⟨v', hv', h2⟩ := key m 1 (fun _ ↦ none) (fun a v ↦ v 0 = f a) a (fun _ ↦ x) ha
      (fun _ ↦ by rw [h0]; exact hx) h1
    have h3 : x = v' 0 := by
      rw [← germ_rep x, ← germ_rep (v' 0)]
      refine germ_eq.2 ?_
      filter_upwards [h1, h2] with i h4 h5
      rw [h4, h5]
    rw [h3]
    exact (hv' 0).1
  let P : Subfield (UP U Ω) :=
    { carrier := Set.range ev
      mul_mem' := by
        intro x y hx hy
        have hxK : x ∈ prodField U fun _ ↦ K := by obtain ⟨t, rfl⟩ := hx; exact hK t
        have hyK : y ∈ prodField U fun _ ↦ K := by obtain ⟨t, rfl⟩ := hy; exact hK t
        refine hfun 2 (fun a ↦ a 0 * a 1) ![x, y] _ (fun j ↦ ?_) (Subfield.mul_mem _ hxK hyK) ?_
        · fin_cases j
          · exact hx
          · exact hy
        · refine germ_eq.1 ?_
          rw [germ_rep]
          exact ((map_mul (germ U) (rep x) (rep y)).trans (by rw [germ_rep, germ_rep])).symm
      one_mem' := by
        refine hfun 0 (fun _ ↦ 1) (fun j ↦ j.elim0) _ (fun j ↦ j.elim0) (Subfield.one_mem _) ?_
        refine germ_eq.1 ?_
        rw [germ_rep]
        exact (map_one (germ U)).symm
      add_mem' := by
        intro x y hx hy
        have hxK : x ∈ prodField U fun _ ↦ K := by obtain ⟨t, rfl⟩ := hx; exact hK t
        have hyK : y ∈ prodField U fun _ ↦ K := by obtain ⟨t, rfl⟩ := hy; exact hK t
        refine hfun 2 (fun a ↦ a 0 + a 1) ![x, y] _ (fun j ↦ ?_) (Subfield.add_mem _ hxK hyK) ?_
        · fin_cases j
          · exact hx
          · exact hy
        · refine germ_eq.1 ?_
          rw [germ_rep]
          exact ((map_add (germ U) (rep x) (rep y)).trans (by rw [germ_rep, germ_rep])).symm
      zero_mem' := by
        refine hfun 0 (fun _ ↦ 0) (fun j ↦ j.elim0) _ (fun j ↦ j.elim0) (Subfield.zero_mem _) ?_
        refine germ_eq.1 ?_
        rw [germ_rep]
        exact (map_zero (germ U)).symm
      neg_mem' := by
        intro x hx
        have hxK : x ∈ prodField U fun _ ↦ K := by obtain ⟨t, rfl⟩ := hx; exact hK t
        refine hfun 1 (fun a ↦ -a 0) (fun _ ↦ x) _ (fun _ ↦ hx) (Subfield.neg_mem _ hxK) ?_
        refine germ_eq.1 ?_
        rw [germ_rep]
        exact ((map_neg (germ U) (rep x)).trans (by rw [germ_rep])).symm
      inv_mem' := by
        intro x hx
        have hxK : x ∈ prodField U fun _ ↦ K := by obtain ⟨t, rfl⟩ := hx; exact hK t
        refine hfun 1 (fun a ↦ (a 0)⁻¹) (fun _ ↦ x) _ (fun _ ↦ hx) (Subfield.inv_mem _ hxK) ?_
        refine germ_eq.1 ?_
        rw [germ_rep]
        exact ((germ_inv (rep x)).trans (by rw [germ_rep])).symm }
  refine ⟨P, ev, rfl, fun j ↦ ⟨Tm.var j, rfl⟩, ?_, key⟩
  rintro _ ⟨t, rfl⟩
  exact hK t

end Small

end P0096
