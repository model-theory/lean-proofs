module

public import Formalized.Common.Forking
public import Formalized.Common.Monster.Types
import Mathlib.Data.Set.Finite.Range

/-!
# Supersimple theories and SU-rank

The usual definitions; see K. Tent and M. Ziegler, *A course in model theory*, Section 8.6. As in
`Formalized.Common.Forking`, the tuples and the sets of parameters lie in an arbitrary model, and
new elements may be taken from an elementary extension.

* `FirstOrder.Language.SURankGE`: the type of the tuple `a` over the set `C` has SU-rank at least
  `n`, where `n` is a natural number.
* `FirstOrder.Language.Theory.HasFiniteSURank`: the types of finite tuples have finite SU-rank.
* `FirstOrder.Language.Theory.IsSupersimple`: the theory is simple, and the type of a finite tuple
  over a set `B` does not fork over some finite subset of `B`.
* `FirstOrder.Language.Theory.IsSimple.isSupersimple`: a simple theory of finite SU-rank is
  supersimple.

The other results of this file show that these notions do not depend on the model in which they are
considered, and that they agree with the definitions in a monster model.

* `FirstOrder.Language.SameType.exists_amalgam`: elementary amalgamation.
* `FirstOrder.Language.Formula.divides_comp_iff`, `FirstOrder.Language.Formula.forks_comp_iff`,
  `FirstOrder.Language.typeForks_comp_iff`, `FirstOrder.Language.suRankGE_comp_iff`: dividing,
  forking and the SU-rank do not change if the model is replaced by an elementary extension.
* `FirstOrder.Language.Formula.Forks.of_comp`: the direction of the statement about forking that
  needs no amalgamation. A formula that forks in an elementary extension forks in the model itself.
* `FirstOrder.Language.suRankGE_iff_of_sameType`: tuples `a`, `c` and `a'`, `c'` with the same type,
  possibly in different models, give types of the same rank.
* `FirstOrder.Language.IsMonster.suRankGE_succ_iff`: in a monster model, the SU-rank satisfies the
  recursion that is the definition in the textbooks: the type of `a` over the small set `C` has rank
  at least `n + 1` if and only if there is a small set `B` that contains `C` such that the type of
  `a` over `B` forks over `C` and has rank at least `n`.
-/

@[expose] public section

universe u v w w₁ w₂ u₁ u₂

open Cardinal

namespace FirstOrder.Language

/-! ### The definitions -/

section SURank

variable (L : Language.{u, v}) {α : Type u₁}

/-- The type of the tuple `a` over the set `C` has **SU-rank at least `n`**. This is defined by
recursion on `n`. Every type has rank at least `0`. A type has rank at least `n + 1` if it has a
forking extension of rank at least `n`: in an elementary extension `N` of the model there are a set
`B` that contains `C` and a tuple `a'` with the same type as `a` over `C` such that the type of `a'`
over `B` forks over `C` and has rank at least `n`. -/
def SURankGE : ℕ → ∀ {M : Type (max u v)} [L.Structure M], (α → M) → Set M → Prop
  | 0, _, _, _, _ => True
  | n + 1, M, _, a, C => ∃ (N : Type (max u v)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (a' : α → N)
      (B : Set N), e '' C ⊆ B ∧ L.SameTypeOver (e '' C) a' (e ∘ a) ∧ L.TypeForks a' B (e '' C) ∧
        SURankGE n a' B

end SURank

namespace Theory

variable {L : Language.{u, v}} (T : L.Theory)

/-- The theory `T` **has finite SU-rank**: for every finite tuple `a` and every set `C` in a model
of `T` there is a number `n` such that the type of `a` over `C` does not have SU-rank at least `n`.
-/
def HasFiniteSURank : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M) (C : Set M),
    ∃ n, ¬ L.SURankGE n a C

/-- The theory `T` is **supersimple**: it is simple, and for every finite tuple `a` and every set
`B` in a model of `T` there is a finite subset `A` of `B` such that the type of `a` over `B` does
not fork over `A`. -/
def IsSupersimple : Prop :=
  T.IsSimple ∧ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M)
    (B : Set M), ∃ A ⊆ B, A.Finite ∧ ¬ L.TypeForks a B A

variable {T}

theorem IsSupersimple.isSimple (h : T.IsSupersimple) : T.IsSimple := h.1

end Theory

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Dependence on the sets -/

section Mono

variable {M : Type w} [L.Structure M] {a : α → M} {b : β → M} {φ : L.Formula (α ⊕ β)}
  {B B' C C' : Set M}

/-- If a formula divides over a set, then it divides over every smaller set. -/
theorem Formula.Divides.mono (h : φ.Divides b C) (hC : C' ⊆ C) : φ.Divides b C' := by
  obtain ⟨N, _, e, k, c, hc, hk⟩ := h
  exact ⟨N, inferInstance, e, k, c, fun i => (hc i).mono (Set.image_mono hC), hk⟩

/-- If a formula forks over a set, then it forks over every smaller set. -/
theorem Formula.Forks.mono (h : φ.Forks b C) (hC : C' ⊆ C) : φ.Forks b C' := by
  obtain ⟨N, _, e, r, n, ψ, d, hd, hφ⟩ := h
  exact ⟨N, inferInstance, e, r, n, ψ, d, fun l => (hd l).mono (Set.image_mono hC), hφ⟩

/-- If the type of `a` over `B` forks over `C`, then this is also true for larger sets `B` and
smaller sets `C`. -/
theorem TypeForks.mono (h : L.TypeForks a B C) (hB : B ⊆ B') (hC : C' ⊆ C) :
    L.TypeForks a B' C' := by
  obtain ⟨n, φ, b, hb, ha, hφ⟩ := h
  exact ⟨n, φ, b, fun i => hB (hb i), ha, hφ.mono hC⟩

end Mono

/-- Tuples with the same type over a set still have the same type over this set after both are
reindexed. -/
theorem SameTypeOver.comp {M : Type w} [L.Structure M] {a a' : α → M} {C : Set M}
    (h : L.SameTypeOver C a a') (f : β → α) : L.SameTypeOver C (a ∘ f) (a' ∘ f) := by
  have := SameType.comp h (Sum.map f id)
  rwa [Sum.elim_comp_map, Sum.elim_comp_map] at this

/-- An elementary embedding preserves and reflects that two tuples have the same type over a set. -/
theorem sameTypeOver_comp_iff {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) {a a' : α → M} {C : Set M} :
    L.SameTypeOver (e '' C) (e ∘ a) (e ∘ a') ↔ L.SameTypeOver C a a' := by
  rw [show e '' C = Set.range (e ∘ ((↑) : C → M)) by rw [Set.range_comp, Subtype.range_coe],
    sameTypeOver_range_iff, ← Sum.comp_elim, ← Sum.comp_elim]
  exact ⟨fun h => (e.sameType _).trans (h.trans (e.sameType _).symm),
    fun h => (e.sameType _).symm.trans (SameType.trans h (e.sameType _))⟩

section Rank

variable {M : Type (max u v)} [L.Structure M] {a a' : α → M} {C C' : Set M} {m n : ℕ}

/-- If a type has rank at least `n`, then it has rank at least `m` for all `m ≤ n`. -/
theorem SURankGE.of_le (h : L.SURankGE n a C) (hmn : m ≤ n) : L.SURankGE m a C := by
  induction m generalizing n M with
  | zero => trivial
  | succ m ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hmn
    obtain ⟨N, _, e, a₁, B, hB, ha, hf, hr⟩ := h
    exact ⟨N, inferInstance, e, a₁, B, hB, ha, hf, ih hr (Nat.le_add_left m n)⟩

/-- The rank of the type of `a` over `C` only depends on this type. -/
theorem SURankGE.of_sameTypeOver (h : L.SURankGE n a C) (ha : L.SameTypeOver C a a') :
    L.SURankGE n a' C := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨N, _, e, a₁, B, hB, ha₁, hf, hr⟩ := h
    exact ⟨N, inferInstance, e, a₁, B, hB, ha₁.trans ((sameTypeOver_comp_iff e).2 ha), hf, hr⟩

/-- The rank over a smaller set is not smaller. -/
theorem SURankGE.mono (h : L.SURankGE n a C) (hC : C' ⊆ C) : L.SURankGE n a C' := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨N, _, e, a₁, B, hB, ha₁, hf, hr⟩ := h
    have hC' := Set.image_mono (f := e) hC
    exact ⟨N, inferInstance, e, a₁, B, hC'.trans hB, ha₁.mono hC', hf.mono subset_rfl hC', hr⟩

/-- If the type of `a` over `B` forks over the subset `C` of `B` and has rank at least `n`, then the
type of `a` over `C` has rank at least `n + 1`. -/
theorem SURankGE.succ {B : Set M} (h : L.SURankGE n a B) (hf : L.TypeForks a B C) (hC : C ⊆ B) :
    L.SURankGE (n + 1) a C := by
  have hid : (ElementaryEmbedding.refl L M : M → M) = id := funext ElementaryEmbedding.refl_apply
  refine ⟨M, inferInstance, ElementaryEmbedding.refl L M, a, B, ?_, ?_, ?_, h⟩ <;>
    rw [hid, Set.image_id]
  exacts [hC, .refl C a, hf]

end Rank

/-- A simple theory of finite SU-rank is supersimple. -/
theorem Theory.IsSimple.isSupersimple {T : L.Theory} (h : T.IsSimple) (h' : T.HasFiniteSURank) :
    T.IsSupersimple := by
  refine ⟨h, fun M _ _ _ m a B => ?_⟩
  -- otherwise there is an infinite sequence of forking extensions, given by finite subsets of `B`
  by_contra! hf
  have key : ∀ (n : ℕ) (A : Set M), A ⊆ B → A.Finite → L.SURankGE n a A := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => trivial
    | succ n ih =>
      intro A hA hfin
      obtain ⟨k, φ, b, hb, ha, hφ⟩ := hf A hA hfin
      exact (ih (A ∪ Set.range b) (Set.union_subset hA (Set.range_subset_iff.2 hb))
        (hfin.union (Set.finite_range b))).succ ⟨k, φ, b, fun i => .inr ⟨i, rfl⟩, ha, hφ⟩
        Set.subset_union_left
  obtain ⟨n, hn⟩ := h' M m a ∅
  exact hn (key n ∅ (Set.empty_subset B) Set.finite_empty)

/-! ### Elementary amalgamation -/

/-- **Elementary amalgamation.** If the family `c` in `M` has the same type as the family `c'` in
`N`, then `M` and `N` have elementary embeddings into a common structure that identify `c` and `c'`.
-/
theorem SameType.exists_amalgam {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty N] {ι : Type u₁} {c : ι → M} {c' : ι → N} (h : L.SameType c c') :
    ∃ (P : Type (max u v w₁ w₂)) (_ : L.Structure P) (f : M ↪ₑ[L] P) (g : N ↪ₑ[L] P),
      f ∘ c = g ∘ c' := by
  let κ : Cardinal.{max u v w₁ w₂} := max ℵ₀ (Order.succ (lift.{max u v w₂} #M))
  obtain ⟨P, _, ⟨g⟩, hP⟩ := exists_isMonster.{u, v, w₂, w₁} (L := L) N κ
  have hκ : lift.{max u v w₁ w₂} #M < lift.{w₁} κ := by
    have h₁ : lift.{max u v w₂} #M < κ := (Order.lt_succ _).trans_le (le_max_right _ _)
    rw [lift_id'.{w₁, max u v w₁ w₂}]
    exact (congrFun lift_umax.{w₁, max u v w₂} #M).trans_lt h₁
  choose ch hch using fun x : Set.range c => x.2
  have h₁ : L.SameType ((↑) : Set.range c → M) (g ∘ c' ∘ ch) := by
    have := (h.comp ch).trans (g.sameType _)
    rwa [show c ∘ ch = ((↑) : Set.range c → M) from funext hch] at this
  obtain ⟨d, hd⟩ := hP.isSaturated.exists_sameType_sumElim (le_max_left _ _)
    ((lift_le.2 (mk_subtype_le _)).trans_lt hκ) hκ h₁ id
  refine ⟨P, inferInstance, ⟨d, fun n φ x => ((hd.comp Sum.inr).comp x φ).symm⟩, g,
    funext fun i => ?_⟩
  have h₂ : d (c i) = g (c' (ch ⟨c i, i, rfl⟩)) :=
    (hd.eq_iff (i := .inr (c i)) (j := .inl ⟨c i, i, rfl⟩)).1 rfl
  exact h₂.trans (congrArg g (h.eq_iff.1 (hch ⟨c i, i, rfl⟩)))

/-- If finitely many formulas with parameters from `M` are satisfied by a tuple of an elementary
extension of `M`, then they are satisfied by a tuple of `M`. -/
theorem ElementaryEmbedding.exists_forall_realize [Finite α] {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) {ι : Type*} {β : ι → Type*}
    {φ : ∀ i, L.Formula (α ⊕ β i)} {b : ∀ i, β i → M} {s : Finset ι} {a : α → N}
    (h : ∀ i ∈ s, (φ i).Realize (Sum.elim a (e ∘ b i))) :
    ∃ a' : α → M, ∀ i ∈ s, (φ i).Realize (Sum.elim a' (b i)) := by
  classical
  let θ : ι → L.Formula (M ⊕ α) := fun i => (φ i).relabel (Sum.elim .inr (.inl ∘ b i))
  obtain ⟨y, hy⟩ := (e.sameType id).symm.exists_forall_realize_sumElim (s.image θ) (x := a) (by
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro i hi
    rw [Formula.realize_relabel, Sum.comp_elim, Sum.elim_comp_inr, ← Function.comp_assoc,
      Sum.elim_comp_inl]
    exact h i hi)
  refine ⟨y, fun i hi => ?_⟩
  have := hy _ (Finset.mem_image_of_mem θ hi)
  rwa [Formula.realize_relabel, Sum.comp_elim, Sum.elim_comp_inr, ← Function.comp_assoc,
    Sum.elim_comp_inl] at this

/-! ### Dividing, forking and the rank do not depend on the model -/

section Invariance

variable [Finite α]

section

variable {M N : Type w} [L.Structure M] [L.Structure N] [Nonempty M] (f : M ↪ₑ[L] N) {a : α → M}
  {b : β → M} {φ : L.Formula (α ⊕ β)} {B C : Set M}

omit [Finite α] in
/-- Two elementary extensions of `M` can be embedded into a common elementary extension. -/
theorem ElementaryEmbedding.exists_amalgam {N₁ : Type w₁} {N₂ : Type w₂} [L.Structure N₁]
    [L.Structure N₂] (e₁ : M ↪ₑ[L] N₁) (e₂ : M ↪ₑ[L] N₂) :
    ∃ (P : Type (max u v w₁ w₂)) (_ : L.Structure P) (f₁ : N₁ ↪ₑ[L] P) (f₂ : N₂ ↪ₑ[L] P),
      f₁ ∘ e₁ = f₂ ∘ e₂ :=
  have : Nonempty N₂ := Nonempty.map e₂ inferInstance
  SameType.exists_amalgam ((e₁.sameType id).symm.trans (e₂.sameType id))

/-- Whether a formula divides over a set does not change if the model is replaced by an elementary
extension. -/
theorem Formula.divides_comp_iff : φ.Divides (f ∘ b) (f '' C) ↔ φ.Divides b C := by
  constructor
  · rintro ⟨N₁, _, e, k, c, hc, hk⟩
    refine ⟨N₁, inferInstance, e.comp f, k, c, fun i => ?_, hk⟩
    have := hc i
    rwa [← Set.image_comp] at this
  · rintro ⟨N₁, _, e, k, c, hc, hk⟩
    obtain ⟨P, _, f₁, g, h⟩ := e.exists_amalgam f
    refine ⟨P, inferInstance, g, k, fun i => f₁ ∘ c i, fun i => ?_, fun s hs => ?_⟩
    · rw [← Set.image_comp, ← Function.comp_assoc, ← h, Set.image_comp, Function.comp_assoc]
      exact (sameTypeOver_comp_iff f₁).2 (hc i)
    · rintro ⟨x, hx⟩
      exact hk s hs (f₁.exists_forall_realize hx)

omit [Finite α] [Nonempty M] in
/-- A formula that forks over a set in an elementary extension of the model forks in the model
itself, because an elementary extension of the extension is one of the model. -/
theorem Formula.Forks.of_comp (h : φ.Forks (f ∘ b) (f '' C)) : φ.Forks b C := by
  obtain ⟨N₁, _, e, r, n, ψ, d, hd, hφ⟩ := h
  refine ⟨N₁, inferInstance, e.comp f, r, n, ψ, d, fun l => ?_, hφ⟩
  have := hd l
  rwa [← Set.image_comp] at this

/-- Whether a formula forks over a set does not change if the model is replaced by an elementary
extension. -/
theorem Formula.forks_comp_iff : φ.Forks (f ∘ b) (f '' C) ↔ φ.Forks b C := by
  constructor
  · exact .of_comp f
  · rintro ⟨N₁, _, e, r, n, ψ, d, hd, hφ⟩
    have : Nonempty N₁ := Nonempty.map e inferInstance
    obtain ⟨P, _, f₁, g, h⟩ := e.exists_amalgam f
    refine ⟨P, inferInstance, g, r, n, ψ, fun l => f₁ ∘ d l, fun l => ?_, fun x hx => ?_⟩
    · rw [← Set.image_comp, ← h, Set.image_comp]
      exact (Formula.divides_comp_iff f₁).2 (hd l)
    · -- otherwise there is such a tuple in `N₁`
      by_contra! hne
      let θ : Option (Fin r) → L.Formula (α ⊕ N₁) := fun o =>
        o.elim (φ.relabel (Sum.map id (e ∘ b))) fun l => ((ψ l).relabel (Sum.map id (d l))).not
      obtain ⟨y, hy⟩ := f₁.exists_forall_realize (φ := θ) (b := fun _ => id) (a := x)
        (s := Finset.univ) (by
          rintro (_ | l) -
          · have := congrArg (· ∘ b) h
            simp only [Function.comp_assoc] at this
            simpa [θ, Formula.realize_relabel, Sum.elim_comp_map, this] using hx
          · simpa [θ, Formula.realize_relabel, Sum.elim_comp_map] using hne l)
      obtain ⟨l, hl⟩ := hφ y (by
        simpa [θ, Formula.realize_relabel, Sum.elim_comp_map] using hy none (Finset.mem_univ _))
      have := hy (some l) (Finset.mem_univ _)
      simp only [θ, Option.elim_some, Formula.realize_not, Formula.realize_relabel,
        Sum.elim_comp_map, Function.comp_id, Function.id_comp] at this
      exact this hl

/-- Whether a type forks over a set does not change if the model is replaced by an elementary
extension. -/
theorem typeForks_comp_iff : L.TypeForks (f ∘ a) (f '' B) (f '' C) ↔ L.TypeForks a B C := by
  constructor
  · rintro ⟨n, φ, b, hb, ha, hφ⟩
    choose b' hb' hb using hb
    obtain rfl : f ∘ b' = b := funext hb
    rw [← Sum.comp_elim, f.map_formula] at ha
    exact ⟨n, φ, b', hb', ha, (Formula.forks_comp_iff f).1 hφ⟩
  · rintro ⟨n, φ, b, hb, ha, hφ⟩
    refine ⟨n, φ, f ∘ b, fun i => Set.mem_image_of_mem f (hb i), ?_,
      (Formula.forks_comp_iff f).2 hφ⟩
    rwa [← Sum.comp_elim, f.map_formula]

end

/-- The SU-rank of a type does not change if the model is replaced by an elementary extension. -/
theorem suRankGE_comp_iff {M N : Type (max u v)} [L.Structure M] [L.Structure N] [Nonempty M]
    (f : M ↪ₑ[L] N) {a : α → M} {C : Set M} {n : ℕ} :
    L.SURankGE n (f ∘ a) (f '' C) ↔ L.SURankGE n a C := by
  constructor
  · intro h
    cases n with
    | zero => trivial
    | succ n =>
      obtain ⟨N₁, _, e, a', B, hB, ha, hf, hr⟩ := h
      have hC : e '' (f '' C) = e.comp f '' C := (Set.image_comp e f C).symm
      rw [hC] at hB ha hf
      exact ⟨N₁, inferInstance, e.comp f, a', B, hB, ha, hf, hr⟩
  · intro h
    induction n generalizing M N with
    | zero => trivial
    | succ n ih =>
      obtain ⟨N₁, _, e, a', B, hB, ha, hf, hr⟩ := h
      have : Nonempty N₁ := Nonempty.map e inferInstance
      obtain ⟨P, _, f₁, g, h⟩ := e.exists_amalgam f
      have hC : g '' (f '' C) = f₁ '' (e '' C) := by
        rw [← Set.image_comp, ← h, Set.image_comp]
      refine ⟨P, inferInstance, g, f₁ ∘ a', f₁ '' B, ?_, ?_, ?_, ih f₁ hr⟩ <;> rw [hC]
      · exact Set.image_mono hB
      · rw [← Function.comp_assoc, ← h, Function.comp_assoc]
        exact (sameTypeOver_comp_iff f₁).2 ha
      · exact (typeForks_comp_iff f₁).2 hf

/-- **The type determines whether it forks.** Let `a`, `b`, `c` be families in `M` and let `a'`,
`b'`, `c'` be families in `N` such that `a`, `b`, `c` together have the same type as `a'`, `b'`,
`c'`. Then the type of `a` over `b` forks over `c` if and only if this is true for `a'`, `b'` and
`c'`. -/
theorem typeForks_iff_of_sameType {M N : Type (max u v)} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] {ι J : Type*} {a : α → M} {b : ι → M} {c : J → M}
    {a' : α → N} {b' : ι → N} {c' : J → N}
    (h : L.SameType (Sum.elim a (Sum.elim b c)) (Sum.elim a' (Sum.elim b' c'))) :
    L.TypeForks a (Set.range b) (Set.range c) ↔ L.TypeForks a' (Set.range b') (Set.range c') := by
  obtain ⟨P, _, f, g, hfg⟩ := h.exists_amalgam
  have h₁ : f ∘ a = g ∘ a' := congrArg (· ∘ Sum.inl) hfg
  have h₂ : f ∘ b = g ∘ b' := congrArg (· ∘ Sum.inr ∘ Sum.inl) hfg
  have h₃ : f ∘ c = g ∘ c' := congrArg (· ∘ Sum.inr ∘ Sum.inr) hfg
  rw [← typeForks_comp_iff f, ← typeForks_comp_iff g, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp, ← Set.range_comp, h₁, h₂, h₃]

/-- **The type determines its rank.** Let `a` and `c` be families in `M` and let `a'` and `c'` be
families in `N` such that `a`, `c` together have the same type as `a'`, `c'`. Then the type of `a`
over `c` and the type of `a'` over `c'` have the same SU-rank. -/
theorem suRankGE_iff_of_sameType {M N : Type (max u v)} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] {ι : Type*} {a : α → M} {c : ι → M} {a' : α → N} {c' : ι → N}
    (h : L.SameType (Sum.elim a c) (Sum.elim a' c')) {n : ℕ} :
    L.SURankGE n a (Set.range c) ↔ L.SURankGE n a' (Set.range c') := by
  obtain ⟨P, _, f, g, hfg⟩ := h.exists_amalgam
  have h₁ : f ∘ a = g ∘ a' := congrArg (· ∘ Sum.inl) hfg
  have h₂ : f ∘ c = g ∘ c' := congrArg (· ∘ Sum.inr) hfg
  rw [← suRankGE_comp_iff f, ← suRankGE_comp_iff g, ← Set.range_comp, ← Set.range_comp, h₁, h₂]

/-- **The SU-rank in a monster model.** Let `a` be a finite tuple and let `C` be a set of fewer than
`κ` elements in a `κ`-monster model. The type of `a` over `C` has rank at least `n + 1` if and only
if there is a set `B` of fewer than `κ` elements that contains `C`, such that the type of `a` over
`B` forks over `C` and has rank at least `n`. -/
theorem IsMonster.suRankGE_succ_iff {κ : Cardinal.{max u v}} {𝕄 : Type (max u v)}
    [L.Structure 𝕄] [Nonempty 𝕄] (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) {a : α → 𝕄} {C : Set 𝕄}
    (hC : #C < κ) {n : ℕ} :
    L.SURankGE (n + 1) a C ↔
      ∃ B, C ⊆ B ∧ #B < κ ∧ L.TypeForks a B C ∧ L.SURankGE n a B := by
  constructor
  · rintro ⟨N, _, e, a', B, hB, ha, ⟨k, φ, b, hb, hφa, hφ⟩, hr⟩
    have : Nonempty N := Nonempty.map e inferInstance
    have hCr : e '' C = Set.range (e ∘ ((↑) : C → 𝕄)) := by
      rw [Set.range_comp, Subtype.range_coe]
    -- `a'` and the parameters `b` have a copy in the monster model
    obtain ⟨d, hd⟩ := h.isSaturated.exists_sameTypeOver_image hκ hC e
      (lift_mk_lt_of_finite hκ) (Sum.elim a' b)
    -- we move the copy such that `a'` corresponds to `a`
    obtain ⟨σ, hσ, hσa⟩ := (h.sameTypeOver_iff hκ hC (lift_mk_lt_of_finite hκ)).1
      ((sameTypeOver_comp_iff e).1 ((hd.comp Sum.inl).symm.trans ha))
    have key : L.SameType (Sum.elim a' (Sum.elim b (e ∘ ((↑) : C → 𝕄))))
        (Sum.elim a (Sum.elim (σ ∘ d ∘ Sum.inr) ((↑) : C → 𝕄))) := by
      rw [hCr, sameTypeOver_range_iff, ← Sum.comp_elim] at hd
      have := (hd.trans ((e.sameType _).symm.trans (σ.sameType _))).comp
        (Equiv.sumAssoc α (Fin k) C).symm
      convert this using 1 <;> funext x <;> rcases x with x | x | x
      · rfl
      · rfl
      · rfl
      · exact (hσa x).symm
      · rfl
      · exact (hσ x x.2).symm
    have key' := key.comp (Sum.map id (Sum.elim id Sum.inr) : α ⊕ ((Fin k ⊕ C) ⊕ C) → _)
    simp only [Sum.elim_comp_map, Sum.comp_elim, Sum.elim_comp_inr, Function.comp_id] at key'
    refine ⟨Set.range (Sum.elim (σ ∘ d ∘ Sum.inr) ((↑) : C → 𝕄)), fun x hx => ⟨.inr ⟨x, hx⟩, rfl⟩,
      ?_, ?_, (suRankGE_iff_of_sameType key).1 (hr.mono ?_)⟩
    · rw [Set.Sum.elim_range, Subtype.range_coe]
      exact (mk_union_le _ _).trans_lt (add_lt_of_lt hκ
        ((Set.finite_range _).mk_lt_aleph0.trans_le hκ) hC)
    · have hf : L.TypeForks a' (Set.range (Sum.elim b (e ∘ ((↑) : C → 𝕄))))
          (Set.range (e ∘ ((↑) : C → 𝕄))) :=
        ⟨k, φ, b, fun i => ⟨.inl i, rfl⟩, hφa, hCr ▸ hφ⟩
      have hiff := typeForks_iff_of_sameType key'
      rw [Subtype.range_coe] at hiff
      exact hiff.1 hf
    · rw [Set.Sum.elim_range, ← hCr]
      exact Set.union_subset (Set.range_subset_iff.2 hb) hB
  · rintro ⟨B, hCB, -, hf, hr⟩
    exact hr.succ hf hCB

end Invariance

end FirstOrder.Language
