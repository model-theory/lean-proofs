module

public import Formalized.P0027.Chain
public import Formalized.P0030.KnightNadel.Start
public import Formalized.P0030.KnightNadel.Step
public import Formalized.P0030.StandardSystem

/-!
# P0030: every Scott set of cardinality at most `ℵ₁` is a standard system

Let `X` be a Scott set of cardinality at most `ℵ₁`. Then `X` is the standard system of a nonstandard
model of Peano arithmetic (`P0030.exists_standardSystem_eq`). This is a theorem of D. Scott for
countable families and of J. Knight and M. Nadel for families of cardinality `ℵ₁`; see J. Knight and
M. Nadel, *Models of arithmetic and closed ideals*, J. Symb. Log. 47 (1982), 833–840.

We work in a countably saturated model `V` of Peano arithmetic. It has a countable nonstandard
submodel `K₀` whose standard system is contained in `X` (`P0030.exists_start`). Along a well-order
of type `ω₁` we construct an increasing chain of countable submodels of `V` whose standard systems
are contained in `X`. At every step one more member of `X` is added to the standard system
(`P0030.exists_hull`). The union of the chain has the standard system `X`.

The construction of the chain does not use that the submodels are countable. It is stated for
submodels of cardinality at most `κ`, where `κ` is an infinite cardinal
(`P0030.exists_submodel_of_step`). The case `κ = ℵ₁` is used in `Formalized.P0030.Ehrenfeucht`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinal

namespace P0030

open P0027

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {α : Type} [LinearOrder α]
  {κ : Cardinal.{0}} {K₀ : Submodel V} {X : Set (Set ℕ)} {A : α → Set ℕ}

/-- The submodel `N` is a possible value of the chain at the index `a`, if the earlier values are
given by `f`: its cardinality is at most `κ`, it contains `K₀` and all earlier submodels, the set
`A a` belongs to its standard system, and its standard system is contained in `X`. -/
structure IsStep (κ : Cardinal.{0}) (K₀ : Submodel V) (X : Set (Set ℕ)) (A : α → Set ℕ) (a : α)
    (f : α → Submodel V) (N : Submodel V) : Prop where
  le : K₀ ≤ N
  le_of_lt : ∀ b < a, f b ≤ N
  mk_le : #N ≤ κ
  mem : A a ∈ N.standardSystem
  subset : N.standardSystem ⊆ X

/-- The union of a part of the chain. -/
theorem exists_union {I : Set α} {f : α → Submodel V}
    (hf : ∀ b ∈ I, IsStep κ K₀ X A b f (f b)) (hX : K₀.standardSystem ⊆ X) :
    ∃ L : Submodel V, (∀ x, x ∈ L ↔ x ∈ K₀ ∨ ∃ b ∈ I, x ∈ f b) ∧ L.standardSystem ⊆ X := by
  obtain ⟨L, hL⟩ := exists_iUnion (𝒞 := insert K₀ (f '' I)) ⟨K₀, .inl rfl⟩ (by
    rintro _ (rfl | ⟨b, hb, rfl⟩) _ (rfl | ⟨b', hb', rfl⟩)
    · exact ⟨_, .inl rfl, le_rfl, le_rfl⟩
    · exact ⟨_, .inr ⟨b', hb', rfl⟩, (hf b' hb').le, le_rfl⟩
    · exact ⟨_, .inr ⟨b, hb, rfl⟩, le_rfl, (hf b hb).le⟩
    · rcases lt_trichotomy b b' with h | rfl | h
      · exact ⟨_, .inr ⟨b', hb', rfl⟩, (hf b' hb').le_of_lt b h, le_rfl⟩
      · exact ⟨_, .inr ⟨b, hb, rfl⟩, le_rfl, le_rfl⟩
      · exact ⟨_, .inr ⟨b, hb, rfl⟩, le_rfl, (hf b hb).le_of_lt b' h⟩)
  have hL' (x : V) : x ∈ L ↔ x ∈ K₀ ∨ ∃ b ∈ I, x ∈ f b := by simp [hL]
  refine ⟨L, hL', ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  rcases (hL' B).mp hB with hB | ⟨b, hb, hB⟩
  exacts [hX ⟨B, hB, rfl⟩, (hf b hb).subset ⟨B, hB, rfl⟩]

/-- **The chain.** Let `X` be a nonempty family of cardinality at most `ℵ₁`, let `κ` be an infinite
cardinal, and let `K₀` be a submodel of cardinality at most `κ` whose standard system is contained
in `X`. Suppose that one can add every member `A` of `X` in one step: every submodel `L` that
contains `K₀`, has cardinality at most `κ`, and has a standard system contained in `X` is contained
in a submodel `N` with the same properties such that `A` belongs to the standard system of `N`. Then
there is a submodel that contains `K₀` and has the standard system `X`. -/
theorem exists_submodel_of_step (hκ : ℵ₀ ≤ κ) (hX : X.Nonempty) (hK₀ : #K₀ ≤ κ)
    (hKX : K₀.standardSystem ⊆ X) (hcard : #X ≤ ℵ₁)
    (hstep : ∀ L : Submodel V, K₀ ≤ L → #L ≤ κ → L.standardSystem ⊆ X → ∀ A ∈ X,
      ∃ N : Submodel V, L ≤ N ∧ #N ≤ κ ∧ A ∈ N.standardSystem ∧ N.standardSystem ⊆ X) :
    ∃ M : Submodel V, K₀ ≤ M ∧ M.standardSystem = X := by
  -- the well-order
  let α : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hα : #α = ℵ₁ := Cardinal.mk_ord_toType _
  have hIio (a : α) : (Set.Iio a).Countable := by
    have h := (Cardinal.mk_Iio_lt a (by rw [hα]; exact (Ordinal.type_toType _).symm)).trans_eq hα
    rwa [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
  -- a list of all sets in `X`
  obtain ⟨A, hA, hA'⟩ : ∃ A : α → Set ℕ, (∀ a, A a ∈ X) ∧ ∀ B ∈ X, ∃ a, A a = B := by
    have : Nonempty X := hX.to_subtype
    obtain ⟨g⟩ : Nonempty (X ↪ α) := by rwa [← hα] at hcard
    refine ⟨fun a ↦ (Function.invFun g a : X).1, fun a ↦ (Function.invFun g a : X).2,
      fun B hB ↦ ?_⟩
    obtain ⟨a, ha⟩ := Function.invFun_surjective g.injective ⟨B, hB⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  -- the chain
  have : Nonempty (Submodel V) := ⟨K₀⟩
  obtain ⟨f, hf⟩ : ∃ f : α → Submodel V, ∀ a, IsStep κ K₀ X A a f (f a) := by
    refine exists_recursion (R := IsStep κ K₀ X A) (fun a f f' N h hN ↦
      ⟨hN.le, fun b hb ↦ h b hb ▸ hN.le_of_lt b hb, hN.mk_le, hN.mem, hN.subset⟩)
      fun a f hf ↦ ?_
    obtain ⟨L, hL, hLX⟩ := exists_union (I := Set.Iio a) hf hKX
    have hLκ : #L ≤ κ := by
      have h₁ : (L : Set V) = (K₀ : Set V) ∪ ⋃ b : Set.Iio a, (f b : Set V) :=
        Set.ext fun y ↦ by simpa using hL y
      change #(L : Set V) ≤ κ
      rw [h₁]
      refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hκ hK₀
        ((Cardinal.mk_iUnion_le _).trans (Cardinal.mul_le_of_le hκ ?_ (ciSup_le' fun b ↦ ?_))))
      exacts [(hIio a).le_aleph0.trans hκ, (hf b b.2).mk_le]
    have hKL : K₀ ≤ L := fun y hy ↦ (hL y).mpr (.inl hy)
    obtain ⟨N, hLN, hN, hAN, hNX⟩ := hstep L hKL hLκ hLX (A a) (hA a)
    exact ⟨N, hKL.trans hLN, fun b hb y hy ↦ hLN ((hL y).mpr (.inr ⟨b, hb, hy⟩)), hN, hAN, hNX⟩
  -- its union
  obtain ⟨M, hM, hMX⟩ := exists_union (I := Set.univ) (fun b _ ↦ hf b) hKX
  refine ⟨M, fun y hy ↦ (hM y).mpr (.inl hy), hMX.antisymm fun B hB ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hA' B hB
  exact Submodel.standardSystem_mono (fun y hy ↦ (hM y).mpr (.inr ⟨a, trivial, hy⟩)) (hf a).mem

/-- **The chain of countable submodels.** Let `K₀` be a countable nonstandard submodel whose
standard system is contained in the Scott set `X`. If the cardinality of `X` is at most `ℵ₁`, then
there is a submodel that contains `K₀` and has the standard system `X`. -/
theorem exists_submodel (hV : CountablySaturated V) (hX : IsScottSet X)
    (hK₀ : (K₀ : Set V).Countable) (hn : ∃ t ∈ K₀, IsNonstandardElement t)
    (hKX : K₀.standardSystem ⊆ X) (hcard : #X ≤ ℵ₁) :
    ∃ M : Submodel V, K₀ ≤ M ∧ M.standardSystem = X := by
  refine exists_submodel_of_step le_rfl hX.nonempty hK₀.le_aleph0 hKX hcard
    fun L hKL hL hLX A hA ↦ ?_
  have hLc : (L : Set V).Countable := Cardinal.le_aleph0_iff_set_countable.mp hL
  obtain ⟨t, ht, htn⟩ := hn
  obtain ⟨c, hc, hcX⟩ := exists_hull hV hX hLc ⟨t, hKL ht, htn⟩ hLX hA
  exact ⟨L.hull c, L.le_hull c, (Submodel.countable_hull hLc c).le_aleph0, hc, hcX⟩

/-- **Every Scott set of cardinality at most `ℵ₁` is the standard system of a nonstandard model of
Peano arithmetic.** -/
theorem exists_standardSystem_eq {X : Set (Set ℕ)} (hX : IsScottSet X) (h : #X ≤ ℵ₁) :
    ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ PA.standardSystem M = X := by
  obtain ⟨V, _, _, K₀, hV, hK₀, ⟨t, ht, htn⟩, hKX⟩ := exists_start hX
  obtain ⟨M, hKM, hM⟩ := exists_submodel hV hX hK₀ ⟨t, ht, htn⟩ hKX h
  obtain ⟨i, hi, hi'⟩ := exists_model_standardSystem_eq M
    ⟨⟨t, hKM ht⟩, (M.isElementary_val.isNonstandardElement_iff _).mp htn⟩
  exact ⟨M, i, hi, hi'.trans (M.standardSystem_eq.trans hM)⟩

end P0030
