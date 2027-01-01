module

public import Formalized.Common.InvariantTypes

/-!
# Kim-forking

Kim-dividing and Kim-forking over models, as in I. Kaplan and N. Ramsey, *On Kim-independence*,
J. Eur. Math. Soc. 22 (2020), Section 3, and the property of stable Kim-forking over models, as in
A. Miguel-Gómez, *On stable Kim-forking and rosy theories*, J. Symb. Log. (2025), Definition 3.1.

These notions are defined in a monster model `𝕄`, that is, in a `κ`-saturated and strongly
`κ`-homogeneous model for a large cardinal `κ` (see `Formalized.Common.Monster`). Global types,
invariant types and Morley sequences are defined in `Formalized.Common.InvariantTypes`. That a
countable set of formulas is inconsistent means that no tuple of `𝕄` satisfies all of them. This is
the usual notion if `κ` is uncountable.

* `FirstOrder.Language.Formula.KimDivides`, `FirstOrder.Language.Formula.KimForks`: the formula
  `φ(x; b)` Kim-divides, or Kim-forks, over `M`.
* `FirstOrder.Language.TypeKimForks`: the type of a tuple over a set Kim-forks over `M`.
* `FirstOrder.Language.GlobalType.IsInvariant.not_kimForks`: a global type that is invariant over
  `M` contains no formula that Kim-forks over `M`.
* `FirstOrder.Language.Formula.IsStableAt`: the formula `φ(x; y, c)` with parameters `c` is stable.
* `FirstOrder.Language.HasStableKimForkingIn`: stable Kim-forking over models in a monster model. As
  a test of the definitions, `FirstOrder.Language.hasStableKimForkingIn_of_isStableAt` says that
  this property holds if all formulas are stable.
* `FirstOrder.Language.GlobalType.ofElementaryEmbedding`: a finite tuple in an elementary extension
  of `𝕄` gives a global type.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {γ : Type u₃} {𝕄 : Type w}
  [L.Structure 𝕄]

/-! ### Kim-dividing and Kim-forking -/

namespace Formula

/-- The formula `φ(x; b)` **Kim-divides** over `M`: there are a global type `q` that is invariant
over `M` and extends the type of `b` over `M`, and a Morley sequence `c₀, c₁, …` of `q` over `M`
such that no tuple satisfies all formulas `φ(x; cᵢ)`.

Miguel-Gómez (Definition 2.4) asks in addition that `c₀` is `b`. In a `κ`-monster model this is the
same if `M` has fewer than `κ` elements: an automorphism over `M` takes `c₀` to `b`, and it fixes
the type `q`. -/
def KimDivides (φ : L.Formula (α ⊕ β)) (b : β → 𝕄) (M : Set 𝕄) : Prop :=
  ∃ q : L.GlobalType 𝕄 β, q.IsInvariant M ∧ q.Realizes M b ∧
    ∃ c : ℕ → β → 𝕄, q.IsMorleySequence M c ∧ ¬∃ a : α → 𝕄, ∀ i, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **Kim-forks** over `M`: it implies a disjunction of finitely many formulas
`ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which Kim-divides over `M`. -/
def KimForks (φ : L.Formula (α ⊕ β)) (b : β → 𝕄) (M : Set 𝕄) : Prop :=
  ∃ (r : ℕ) (n : Fin r → ℕ) (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → 𝕄),
    (∀ l, (ψ l).KimDivides (d l) M) ∧
    ∀ a : α → 𝕄, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable {M : Set 𝕄}

/-- A formula that Kim-divides Kim-forks. -/
theorem KimDivides.kimForks {n : ℕ} {φ : L.Formula (α ⊕ Fin n)} {b : Fin n → 𝕄}
    (h : φ.KimDivides b M) : φ.KimForks b M :=
  ⟨1, fun _ => n, fun _ => φ, fun _ => b, fun _ => h, fun _ ha => ⟨0, ha⟩⟩

/-- A formula that implies a formula that Kim-forks also Kim-forks. -/
theorem KimForks.of_imp {φ : L.Formula (α ⊕ β)} {ψ : L.Formula (α ⊕ γ)} {b : β → 𝕄} {c : γ → 𝕄}
    (h : ψ.KimForks c M)
    (hφ : ∀ a : α → 𝕄, φ.Realize (Sum.elim a b) → ψ.Realize (Sum.elim a c)) : φ.KimForks b M :=
  let ⟨r, n, χ, d, hd, hψ⟩ := h
  ⟨r, n, χ, d, hd, fun a ha => hψ a (hφ a ha)⟩

end Formula

variable (L) in
/-- The type of the tuple `a` over the set `B` **Kim-forks** over `M`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that Kim-forks over `M`.

Some authors only ask that the type implies a formula that Kim-forks over `M`. If `𝕄` is
`κ`-saturated for an uncountable cardinal `κ` and `B` has fewer than `κ` elements, then this is the
same by compactness: one formula of the type implies it, and this formula Kim-forks as well
(`FirstOrder.Language.Formula.KimForks.of_imp`). -/
def TypeKimForks (a : α → 𝕄) (B M : Set 𝕄) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.KimForks b M

/-- In the definition of `TypeKimForks` the variables for the parameters may be indexed by any
finite type. -/
theorem Formula.KimForks.typeKimForks [Finite β] {φ : L.Formula (α ⊕ β)} {b : β → 𝕄} {B M : Set 𝕄}
    (h : φ.KimForks b M) (hb : ∀ i, b i ∈ B) {a : α → 𝕄} (ha : φ.Realize (Sum.elim a b)) :
    L.TypeKimForks a B M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  have key (x : α → 𝕄) : (φ.relabel (Sum.map id e)).Realize (Sum.elim x (b ∘ e.symm)) ↔
      φ.Realize (Sum.elim x b) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc,
      _root_.Equiv.symm_comp_self, Function.comp_id, Function.comp_id]
  exact ⟨n, φ.relabel (Sum.map id e), b ∘ e.symm, fun i => hb _, (key a).2 ha,
    h.of_imp fun x => (key x).1⟩

/-! ### Invariant types do not Kim-fork -/

/-- Two tuples that realize the restriction of a global type to the set `A` have the same type
over `A`. -/
theorem GlobalType.Realizes.sameTypeOver {p : L.GlobalType 𝕄 α} {A : Set 𝕄} {a b : α → 𝕄}
    (ha : p.Realizes A a) (hb : p.Realizes A b) : L.SameTypeOver A a b := fun φ =>
  (ha.realize_iff φ _ fun c => c.2).symm.trans (hb.realize_iff φ _ fun c => c.2)

/-- **Invariant types do not Kim-fork.** Let `𝕄` be `κ`-saturated for an uncountable cardinal `κ`. A
global type that is invariant over `M` contains no formula that Kim-forks over `M`. -/
theorem GlobalType.IsInvariant.not_kimForks [Finite α] {κ : Cardinal.{w}}
    (h𝕄 : L.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ) {p : L.GlobalType 𝕄 α} {M : Set 𝕄}
    (hp : p.IsInvariant M) {φ : L.Formula (α ⊕ β)} {b : β → 𝕄} (hφ : p.Contains φ b) :
    ¬ φ.KimForks b M := by
  classical
  rintro ⟨r, n, ψ, d, hψ, himp⟩
  -- the type contains one of the formulas that Kim-divide
  obtain ⟨l, hl⟩ : ∃ l, p.Contains (ψ l) (d l) := by
    by_contra! hno
    obtain ⟨a, ha⟩ := p.exists_realize (insert (φ.relabel (Sum.map id b))
      (Finset.univ.image fun l => (ψ l).not.relabel (Sum.map id (d l)))) fun χ hχ => by
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hχ) with rfl | hχ
        · exact hφ
        · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hχ
          exact contains_not.2 (hno l)
    obtain ⟨l, hl⟩ := himp a ((contains_iff_realize a).1 (ha _ (Finset.mem_insert_self _ _)))
    exact Formula.realize_not.1 ((contains_iff_realize a).1 (ha _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ l))))) hl
  obtain ⟨q, -, hq, c, hc, hno⟩ := hψ l
  -- so it contains the same formula for all tuples of the Morley sequence
  have hcl (i : ℕ) : p.Contains (ψ l) (c i) :=
    (hp _ _ _ _ (((hc i).mono Set.subset_union_left).sameTypeOver hq)).2 hl
  -- and these countably many formulas have a common solution
  obtain ⟨a, ha⟩ := exists_realizes h𝕄 hκ.le (lift_mk_lt_of_finite hκ.le)
    ((Set.countable_iUnion fun i => Set.countable_range (c i)).le_aleph0.trans_lt hκ) p
  exact hno ⟨a, fun i => (ha.realize_iff _ _ fun k => Set.mem_iUnion.2 ⟨i, k, rfl⟩).1 (hcl i)⟩

/-! ### Stable Kim-forking -/

/-- The formula `φ(x; y, c)` with the parameters `c` is **stable**: there are no tuples `aᵢ` and
`bⱼ`, for all natural numbers `i` and `j`, such that `φ(aᵢ; bⱼ, c)` is true if and only if
`i < j`. -/
def Formula.IsStableAt (φ : L.Formula (α ⊕ (β ⊕ γ))) (c : γ → 𝕄) : Prop :=
  ¬∃ (a : ℕ → α → 𝕄) (b : ℕ → β → 𝕄),
    ∀ i j, φ.Realize (Sum.elim (a i) (Sum.elim (b j) c)) ↔ i < j

variable (L 𝕄) in
/-- The `κ`-monster model `𝕄` has **stable Kim-forking over models**. Let `M` be an elementary
submodel of `𝕄`, let `B` be a set that contains `M` and has fewer than `κ` elements, and let `a` be
a finite tuple whose type over `B` Kim-forks over `M`. Then this type contains a formula
`φ(x; b, c)` that Kim-forks over `M`, with finite tuples `b` from `B` and `c` from `M`, such that
`φ(x; y, c)` is stable. Every type over `B` is the type of such a tuple `a`, because `𝕄` is
saturated. -/
def HasStableKimForkingIn (κ : Cardinal.{w}) : Prop :=
  ∀ (M : L.ElementarySubstructure 𝕄) (B : Set 𝕄), (M : Set 𝕄) ⊆ B → #B < κ →
    ∀ (m : ℕ) (a : Fin m → 𝕄), L.TypeKimForks a B M →
      ∃ (n l : ℕ) (φ : L.Formula (Fin m ⊕ (Fin n ⊕ Fin l))) (b : Fin n → 𝕄) (c : Fin l → 𝕄),
        (∀ i, b i ∈ B) ∧ (∀ i, c i ∈ M) ∧ φ.IsStableAt c ∧
          φ.Realize (Sum.elim a (Sum.elim b c)) ∧ φ.KimForks (Sum.elim b c) M

/-- If all formulas are stable in `𝕄`, then `𝕄` has stable Kim-forking over models. -/
theorem hasStableKimForkingIn_of_isStableAt
    (h : ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ (Fin n ⊕ Fin 0))), φ.IsStableAt (Fin.elim0 : _ → 𝕄))
    (κ : Cardinal.{w}) : L.HasStableKimForkingIn 𝕄 κ := by
  rintro M B - - m a ⟨n, φ, b, hb, hab, hφ⟩
  have key (x : Fin m → 𝕄) : (φ.relabel (Sum.map id Sum.inl)).Realize
      (Sum.elim x (Sum.elim b (Fin.elim0 : Fin 0 → 𝕄))) ↔ φ.Realize (Sum.elim x b) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inl]
  exact ⟨n, 0, φ.relabel (Sum.map id Sum.inl), b, Fin.elim0, hb, fun i => i.elim0, h _ _ _,
    (key a).2 hab, hφ.of_imp fun x => (key x).1⟩

/-! ### Global types from elementary extensions -/

namespace GlobalType

variable [Finite α] {N : Type*} [L.Structure N] (e : 𝕄 ↪ₑ[L] N) (q : α → N)

/-- The **type over `𝕄`** of a finite tuple `q` in an elementary extension of `𝕄`. -/
def ofElementaryEmbedding : L.GlobalType 𝕄 α where
  formulas := {φ | φ.Realize (Sum.elim q e)}
  exists_realize s hs := by
    classical
    obtain ⟨a, ha⟩ := (e.sameType id).symm.exists_forall_realize_sumElim
      (s.image fun φ => φ.relabel Sum.swap) (x := q) fun ψ hψ => by
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
        rw [Formula.realize_relabel, Sum.elim_swap]
        exact hs hφ
    refine ⟨a, fun φ hφ => ?_⟩
    have := ha _ (Finset.mem_image_of_mem _ hφ)
    rwa [Formula.realize_relabel, Sum.elim_swap] at this
  mem_or_not_mem _ := (em _).imp id Formula.realize_not.2

theorem contains_ofElementaryEmbedding {φ : L.Formula (α ⊕ β)} {b : β → 𝕄} :
    (ofElementaryEmbedding e q).Contains φ b ↔ φ.Realize (Sum.elim q (e ∘ b)) := by
  refine Formula.realize_relabel.trans ?_
  rw [Sum.elim_comp_map, Function.comp_id]

end GlobalType

end FirstOrder.Language
