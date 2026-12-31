module

public import Formalized.Common.NSOP1.Sequences
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Limit types

Let `𝒰` be an ultrafilter on the set of all `γ`-tuples of elements of the monster model `𝕄`. The
**limit type** of `𝒰` consists of all formulas `φ(x; b)` with parameters from `𝕄` that are true for
`𝒰`-almost all tuples `x`. It is a complete type over `𝕄`. We do not introduce this type as an
object. Instead we say when a tuple realizes its restriction to a set `B`.

* `FirstOrder.Language.RealizesLimit 𝒰 B a`: the tuple `a` realizes the restriction of the limit
  type of `𝒰` to `B`.
* `FirstOrder.Language.exists_realizesLimit`: over a small set there is such a tuple, and by
  `FirstOrder.Language.RealizesLimit.conjOver` all of them are conjugate.
* `FirstOrder.Language.RealizesLimit.conjOver_union`: if `𝒰` is concentrated on tuples from the set
  `M`, then the limit type is invariant over `M`: tuples from `B` that are conjugate over `M` are
  conjugate over `M` and `a`.
* `FirstOrder.Language.exists_ultrafilter_realizesLimit`: a filter on the set of all tuples that is
  compatible with the type of `a` over `B` can be extended to an ultrafilter whose limit type over
  `B` is the type of `a`.
* `FirstOrder.Language.RealizesLimit.sumElim`: the product of two limit types.
* `FirstOrder.Language.IsLimitSeq 𝒰 D a`: the sequence `a₀, a₁, …` is a Morley sequence of the limit
  type over `D`, that is, `aₙ` realizes the restriction to `D` and the entries of `a₀, …, aₙ₋₁`.
* `FirstOrder.Language.IsLimitSeq.isIndiscernibleSeq`: if `𝒰` is concentrated on tuples from `D`,
  then such a sequence is indiscernible over `D`.

Two kinds of ultrafilters are used. If `𝒰` is concentrated on tuples from a model `M`, then we get
exactly the types that are finitely satisfiable in `M`. If `z₀, z₁, …` is a sequence of tuples and
`𝒱` a nonprincipal ultrafilter on `ℕ`, then the image of `𝒱` under `z` gives the limit of the types
of the tuples `zₙ`.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set Filter

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {B C D M : Set 𝕄} {γ : Type u₁}
  {δ : Type u₂} {𝒰 : Ultrafilter (γ → 𝕄)} {a a' : γ → 𝕄}

/-! ### Realizations of limit types -/

variable (L) in
/-- The tuple `a` **realizes the limit type** of the ultrafilter `𝒰` over the set `B`: a formula
`φ(x; b)` with parameters `b` from `B` is true for `a` if and only if it is true for `𝒰`-almost all
tuples `x`. -/
def RealizesLimit (𝒰 : Ultrafilter (γ → 𝕄)) (B : Set 𝕄) (a : γ → 𝕄) : Prop :=
  ∀ ⦃m : ℕ⦄ (φ : L.Formula (γ ⊕ Fin m)) (b : Fin m → 𝕄), (∀ i, b i ∈ B) →
    (φ.Realize (Sum.elim a b) ↔ ∀ᶠ x in 𝒰, φ.Realize (Sum.elim x b))

namespace RealizesLimit

theorem mono (h : L.RealizesLimit 𝒰 B a) (hC : C ⊆ B) : L.RealizesLimit 𝒰 C a :=
  fun _ φ b hb => h φ b fun i => hC (hb i)

/-- The parameters may be tuples of any length. -/
theorem realize_iff (h : L.RealizesLimit 𝒰 B a) (φ : L.Formula (γ ⊕ δ)) {b : δ → 𝕄}
    (hb : ∀ i, b i ∈ B) : φ.Realize (Sum.elim a b) ↔ ∀ᶠ x in 𝒰, φ.Realize (Sum.elim x b) := by
  -- only finitely many of the parameters occur in the formula
  obtain ⟨n, m, f, g, φ', -, -, hφ'⟩ := φ.exists_fin_sum
  have key (x : γ → 𝕄) : φ.Realize (Sum.elim x b) ↔
      (φ'.relabel (Sum.map f id)).Realize (Sum.elim x (b ∘ g)) := by
    rw [hφ', Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  simp only [key]
  exact h _ (b ∘ g) fun i => hb (g i)

/-- An automorphism that fixes `B`. -/
theorem image (h : L.RealizesLimit 𝒰 B a) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes B) :
    L.RealizesLimit 𝒰 B (σ ∘ a) := fun m φ b hb => by
  rw [← h φ b hb, σ.sameType (Sum.elim a b) φ, Sum.comp_elim, hσ.comp_eq hb]

/-- A subtuple realizes the limit type of the image of the ultrafilter. -/
theorem comp (h : L.RealizesLimit 𝒰 B a) (f : δ → γ) :
    L.RealizesLimit (𝒰.map fun x => x ∘ f) B (a ∘ f) := fun m φ b hb => by
  simpa only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Ultrafilter.coe_map,
    eventually_map] using h (φ.relabel (Sum.map f id)) b hb

/-- If the tuple `a` realizes the limit type of `𝒱` over `B`, and if almost all tuples in the sense
of `𝒱` realize the limit type of `𝒰` over the subset `C` of `B`, then `a` realizes the limit type of
`𝒰` over `C`. -/
theorem of_eventually {𝒱 : Ultrafilter (γ → 𝕄)} (h : L.RealizesLimit 𝒱 B a) (hC : C ⊆ B)
    (h' : ∀ᶠ x in 𝒱, L.RealizesLimit 𝒰 C x) : L.RealizesLimit 𝒰 C a := fun _ φ b hb => by
  rw [h φ b fun i => hC (hb i), eventually_congr (h'.mono fun x hx => hx φ b hb), eventually_const]

/-- If a set of tuples is type-definable over `B` and contains `𝒰`-almost all tuples, then it
contains each realization of the limit type of `𝒰` over `B`. -/
theorem mem_of_typeDefinable (h : L.RealizesLimit 𝒰 B a) {X : Set (γ → 𝕄)}
    (hX : B.TypeDefinable L X) (h𝒰 : ∀ᶠ x in 𝒰, x ∈ X) : a ∈ X := by
  obtain ⟨Φ, rfl⟩ := typeDefinable_iff_exists_formula.1 hX
  intro φ hφ
  have := h.realize_iff (φ.relabel Sum.swap) (b := ((↑) : B → 𝕄)) fun i => i.2
  simp only [Formula.realize_relabel, Sum.elim_swap] at this
  exact this.2 (h𝒰.mono fun x hx => hx φ hφ)

/-- **The product of two limit types.** Let `𝒰` be concentrated on tuples from `B`. If `b` realizes
the limit type of `𝒱` over `B`, and `a` realizes the limit type of `𝒰` over `B` and `b`, then `a, b`
realizes over `B` the limit type of the product of `𝒰` and `𝒱`: a formula is true for `a, b` if and
only if it is true for `x, y` for `𝒰`-almost all `x` and `𝒱`-almost all `y`. -/
theorem sumElim {𝒱 : Ultrafilter (δ → 𝕄)} {b : δ → 𝕄}
    (ha : L.RealizesLimit 𝒰 (B ∪ range b) a) (hb : L.RealizesLimit 𝒱 B b)
    (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ B) :
    L.RealizesLimit (𝒰.bind fun x => 𝒱.map (Sum.elim x)) B (Sum.elim a b) := by
  intro m φ d hd
  -- the formula `φ(x, y; d)`, first with the parameters `y, d` and then with the parameters `x, d`
  have h₁ (x : γ → 𝕄) (y : δ → 𝕄) : (φ.relabel (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))
      (Sum.inr ∘ Sum.inr) : (γ ⊕ δ) ⊕ Fin m → γ ⊕ (δ ⊕ Fin m))).Realize
        (Sum.elim x (Sum.elim y d)) ↔ φ.Realize (Sum.elim (Sum.elim x y) d) := by
    rw [Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim]
    rfl
  have h₂ (x : γ → 𝕄) (y : δ → 𝕄) : (φ.relabel (Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl)
      (Sum.inr ∘ Sum.inr) : (γ ⊕ δ) ⊕ Fin m → δ ⊕ (γ ⊕ Fin m))).Realize
        (Sum.elim y (Sum.elim x d)) ↔ φ.Realize (Sum.elim (Sum.elim x y) d) := by
    rw [Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim]
    rfl
  rw [← h₁, ha.realize_iff _
    (Sum.forall.2 ⟨fun i => .inr (mem_range_self i), fun i => .inl (hd i)⟩)]
  refine eventually_congr (h𝒰.mono fun x hx => ?_)
  rw [h₁, ← h₂, hb.realize_iff _ (Sum.forall.2 ⟨hx, hd⟩)]
  exact eventually_congr (.of_forall fun y => h₂ x y)

/-- If `𝒰` is concentrated on tuples from `M`, then the limit type is invariant over `M`. -/
theorem realize_iff_of_conjOver (h : L.RealizesLimit 𝒰 B a) (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M)
    {b b' : δ → 𝕄} (hb : ∀ i, b i ∈ B) (hb' : ∀ i, b' i ∈ B) (hbb' : L.ConjOver M b b')
    (φ : L.Formula (γ ⊕ δ)) : φ.Realize (Sum.elim a b) ↔ φ.Realize (Sum.elim a b') := by
  rw [h.realize_iff φ hb, h.realize_iff φ hb']
  refine eventually_congr (h𝒰.mono fun x hx => ?_)
  obtain ⟨σ, hσ, rfl⟩ := hbb'
  rw [σ.sameType _ φ, Sum.comp_elim, hσ.comp_eq hx]

/-- An automorphism that fixes `M`, if `𝒰` is concentrated on tuples from `M`. -/
theorem image_of_fixes (h : L.RealizesLimit 𝒰 B a) (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M)
    {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes M) : L.RealizesLimit 𝒰 (σ '' B) (σ ∘ a) := fun m φ b hb => by
  choose b' hb' hbb' using hb
  obtain rfl : σ ∘ b' = b := funext hbb'
  rw [← Sum.comp_elim, ← σ.sameType _ φ, h φ b' hb']
  refine eventually_congr (h𝒰.mono fun x hx => ?_)
  rw [σ.sameType _ φ, Sum.comp_elim, hσ.comp_eq hx]

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- If almost all tuples are conjugate to `c` over the small subset `C` of `B`, then `a` is
conjugate to `c` over `C`. -/
theorem conjOver_of_eventually [SmallerThan κ C] [SmallerThan κ γ] (h : L.RealizesLimit 𝒰 B a)
    (hC : C ⊆ B) {c : γ → 𝕄} (hc : ∀ᶠ x in 𝒰, L.ConjOver C c x) : L.ConjOver C c a :=
  conjOver_iff_sameTypeOver.2 (SameType.of_forall_imp fun φ hφ =>
    (h.realize_iff φ fun i => hC i.2).2 (hc.mono fun _ hx => (hx.sameTypeOver φ).1 hφ))

/-- Two realizations of the limit type over `B` are conjugate over `B`. -/
theorem conjOver [SmallerThan κ B] [SmallerThan κ γ] (h : L.RealizesLimit 𝒰 B a)
    (h' : L.RealizesLimit 𝒰 B a') : L.ConjOver B a a' :=
  conjOver_iff_sameTypeOver.2 fun φ =>
    (h.realize_iff φ fun i => i.2).trans (h'.realize_iff φ fun i => i.2).symm

/-- Let `𝒰` be concentrated on tuples from `M`, and let `a` realize the limit type of `𝒰` over
`M ∪ b` and over `M ∪ b'`. If `b` and `b'` are conjugate over `M`, then they are conjugate over `M`
and `a`. -/
theorem conjOver_union_range [SmallerThan κ M] [SmallerThan κ γ] [SmallerThan κ δ] {b b' : δ → 𝕄}
    (h : L.RealizesLimit 𝒰 (M ∪ range b) a) (h' : L.RealizesLimit 𝒰 (M ∪ range b') a)
    (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M) (hb : L.ConjOver M b b') :
    L.ConjOver (M ∪ range a) b b' := by
  obtain ⟨σ, hσ, rfl⟩ := hb
  have h₁ := h.image_of_fixes h𝒰 hσ
  rw [image_union, hσ.image_eq, ← range_comp] at h₁
  obtain ⟨τ, hτ, hτa⟩ := h₁.conjOver h'
  refine ⟨τ.comp σ, .union ((hτ.mono subset_union_left).comp hσ) (Equiv.fixes_range_iff.2 hτa), ?_⟩
  exact Equiv.fixes_range_iff.1 (hτ.mono subset_union_right)

/-- If `𝒰` is concentrated on tuples from `M` and `a` realizes the limit type over `B`, then tuples
from `B` that are conjugate over `M` are conjugate over `M` and `a`. -/
theorem conjOver_union [SmallerThan κ M] [SmallerThan κ γ] [SmallerThan κ δ]
    (h : L.RealizesLimit 𝒰 B a) (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M) (hM : M ⊆ B) {b b' : δ → 𝕄}
    (hb : ∀ i, b i ∈ B) (hb' : ∀ i, b' i ∈ B) (hbb' : L.ConjOver M b b') :
    L.ConjOver (M ∪ range a) b b' :=
  (h.mono (union_subset hM (range_subset_iff.2 hb))).conjOver_union_range
    (h.mono (union_subset hM (range_subset_iff.2 hb'))) h𝒰 hbb'

end RealizesLimit

/-- Let `𝓕` be a filter on the set of all tuples. Suppose that no formula with parameters from `B`
that is true for `a` is false for `𝓕`-almost all tuples. Then `a` realizes the limit type over `B`
of an ultrafilter that contains `𝓕`. -/
theorem exists_ultrafilter_realizesLimit {𝓕 : Filter (γ → 𝕄)} {a : γ → 𝕄}
    (h : ∀ φ : L.Formula (γ ⊕ B), φ.Realize (Sum.elim a Subtype.val) →
      ∃ᶠ x in 𝓕, φ.Realize (Sum.elim x Subtype.val)) :
    ∃ 𝒰 : Ultrafilter (γ → 𝕄), (𝒰 : Filter (γ → 𝕄)) ≤ 𝓕 ∧ L.RealizesLimit 𝒰 B a := by
  -- the filter that is generated by `𝓕` and the formulas in the type of `a` over `B`
  let 𝓖 : Filter (γ → 𝕄) :=
    { sets := {S | ∃ φ : L.Formula (γ ⊕ B), φ.Realize (Sum.elim a Subtype.val) ∧
        ∀ᶠ x in 𝓕, φ.Realize (Sum.elim x Subtype.val) → x ∈ S}
      univ_sets := ⟨⊤, Formula.realize_top.2 trivial, by simp⟩
      sets_of_superset := fun ⟨φ, hφ, hS⟩ hST => ⟨φ, hφ, hS.mono fun x hx h => hST (hx h)⟩
      inter_sets := fun ⟨φ, hφ, hS⟩ ⟨φ', hφ', hT⟩ => ⟨φ ⊓ φ', Formula.realize_inf.2 ⟨hφ, hφ'⟩, by
        filter_upwards [hS, hT] with x hx hx' h
        exact ⟨hx (Formula.realize_inf.1 h).1, hx' (Formula.realize_inf.1 h).2⟩⟩ }
  have : 𝓖.NeBot := ⟨fun h₀ => by
    obtain ⟨φ, hφ, hφ'⟩ : ∅ ∈ 𝓖 := h₀ ▸ mem_bot
    exact h φ hφ hφ'⟩
  have key (φ : L.Formula (γ ⊕ B)) (hφ : φ.Realize (Sum.elim a Subtype.val)) :
      ∀ᶠ x : γ → 𝕄 in Ultrafilter.of 𝓖, φ.Realize (Sum.elim x Subtype.val) :=
    Ultrafilter.of_le 𝓖 ⟨φ, hφ, .of_forall fun _ => id⟩
  refine ⟨Ultrafilter.of 𝓖, (Ultrafilter.of_le 𝓖).trans fun S hS =>
    ⟨⊤, Formula.realize_top.2 trivial, mem_of_superset hS fun x hx _ => hx⟩, fun m φ b hb => ?_⟩
  let φ' : L.Formula (γ ⊕ B) := φ.relabel (Sum.map id fun i => ⟨b i, hb i⟩)
  have hφ' (x : γ → 𝕄) : φ'.Realize (Sum.elim x Subtype.val) ↔ φ.Realize (Sum.elim x b) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    exact Iff.rfl
  simp only [← hφ']
  refine ⟨key φ', fun hφ => by_contra fun hna => ?_⟩
  exact Ultrafilter.eventually_not.1 (key φ'.not (Formula.realize_not.2 hna)) hφ

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

variable (L) in
/-- Over a small set the limit type is realized. -/
theorem exists_realizesLimit (𝒰 : Ultrafilter (γ → 𝕄)) (B : Set 𝕄) [SmallerThan κ B]
    [SmallerThan κ γ] : ∃ a, L.RealizesLimit 𝒰 B a := by
  -- the formulas over `B` that are true for almost all tuples are finitely satisfiable
  let Φ : Set (L.Formula (B ⊕ γ)) := {θ | ∀ᶠ x : γ → 𝕄 in 𝒰, θ.Realize (Sum.elim (↑) x)}
  obtain ⟨a, ha⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).exists_realize_of_small
    RegularUncountable.aleph0_lt.le (SmallerThan.lift_mk_lt κ B) (SmallerThan.lift_mk_lt κ γ) (↑) Φ
    fun s hs => ((eventually_all_finset s).2 hs).exists
  -- what is true for almost all tuples is true for `a`
  have key {m : ℕ} (φ : L.Formula (γ ⊕ Fin m)) (b : Fin m → 𝕄) (hb : ∀ i, b i ∈ B)
      (h : ∀ᶠ x in 𝒰, φ.Realize (Sum.elim x b)) : φ.Realize (Sum.elim a b) := by
    let θ : L.Formula (B ⊕ γ) := φ.relabel (Sum.elim .inr fun i => .inl ⟨b i, hb i⟩)
    have hθ (x : γ → 𝕄) : θ.Realize (Sum.elim (↑) x) ↔ φ.Realize (Sum.elim x b) := by
      rw [Formula.realize_relabel, Sum.comp_elim]
      exact Iff.rfl
    exact (hθ a).1 (ha θ (h.mono fun x => (hθ x).2))
  refine ⟨a, fun m φ b hb => ⟨fun h => ?_, key φ b hb⟩⟩
  by_contra H
  exact Formula.realize_not.1 (key φ.not b hb ((Ultrafilter.eventually_not.2 H).mono
    fun _ => Formula.realize_not.2)) h

/-- Let `X` be a set of pairs `x, y` of small tuples that is type-definable over the small set `B`,
such that `y` is determined by `x`. Let `𝒰` be concentrated on `X`. If the pair `a, c` belongs to
`X`, and if `a` realizes over `B` the limit type of the first component, then the pair `a, c`
realizes the limit type of `𝒰` over `B`. -/
theorem RealizesLimit.of_typeDefinable [SmallerThan κ B] [SmallerThan κ γ] [SmallerThan κ δ]
    {𝒰 : Ultrafilter (γ ⊕ δ → 𝕄)} {X : Set (γ ⊕ δ → 𝕄)} (hX : B.TypeDefinable L X)
    (h𝒰 : ∀ᶠ x in 𝒰, x ∈ X)
    (hfun : ∀ x y y', Sum.elim x y ∈ X → Sum.elim x y' ∈ X → y = y') {c : δ → 𝕄}
    (ha : L.RealizesLimit (𝒰.map fun x => x ∘ Sum.inl) B a) (hc : Sum.elim a c ∈ X) :
    L.RealizesLimit 𝒰 B (Sum.elim a c) := by
  -- some pair in `X` realizes the limit type, and its first component is conjugate to `a`
  obtain ⟨t, ht⟩ := exists_realizesLimit L 𝒰 B
  obtain ⟨σ, hσ, rfl⟩ := (ht.comp Sum.inl).conjOver ha
  have h : σ ∘ t ∈ X := (hX.equiv_comp_mem_iff σ hσ t).2 (ht.mem_of_typeDefinable hX h𝒰)
  rw [← Sum.elim_comp_inl_inr (σ ∘ t)] at h
  rw [hfun _ _ _ hc h]
  exact (Sum.elim_comp_inl_inr (σ ∘ t)).symm ▸ ht.image hσ

/-! ### The limit of a sequence -/

/-- The image of a fixed nonprincipal ultrafilter on `ℕ` under the sequence `z` of tuples. Its limit
type is the limit of the types of the members of `z`. -/
noncomputable def seqLimit (z : ℕ → γ → 𝕄) : Ultrafilter (γ → 𝕄) := (hyperfilter ℕ).map z

omit κ [L.Structure 𝕄] [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- What is true for all but finitely many members of `z` is true for almost all tuples. -/
theorem eventually_seqLimit {z : ℕ → γ → 𝕄} {p : (γ → 𝕄) → Prop} (k : ℕ)
    (h : ∀ n, k ≤ n → p (z n)) : ∀ᶠ x in seqLimit z, p x :=
  eventually_map.2 ((eventually_atTop.2 ⟨k, h⟩).filter_mono Nat.hyperfilter_le_atTop)

omit κ [L.Structure 𝕄] [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- What is true for almost all tuples is true for infinitely many members of `z`. -/
theorem exists_of_eventually_seqLimit {z : ℕ → γ → 𝕄} {p : (γ → 𝕄) → Prop}
    (h : ∀ᶠ x in seqLimit z, p x) (k : ℕ) : ∃ n, k ≤ n ∧ p (z n) :=
  (((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop).and (eventually_map.1 h)).exists

/-! ### Morley sequences of limit types -/

variable (L) in
/-- The sequence `a₀, a₁, …` is a **Morley sequence** of the limit type of `𝒰` over the set `D`:
each `aₙ` realizes the limit type over `D` and the entries of `a₀, …, aₙ₋₁`. -/
def IsLimitSeq (𝒰 : Ultrafilter (γ → 𝕄)) (D : Set 𝕄) (a : ℕ → γ → 𝕄) : Prop :=
  ∀ n, L.RealizesLimit 𝒰 (D ∪ entries a (Iio n)) (a n)

variable (L) in
/-- Over a small set the limit type has a Morley sequence. The first member can be prescribed. -/
theorem exists_isLimitSeq (𝒰 : Ultrafilter (γ → 𝕄)) (D : Set 𝕄) [SmallerThan κ D]
    [SmallerThan κ γ] {b : γ → 𝕄} (hb : L.RealizesLimit 𝒰 D b) :
    ∃ a, L.IsLimitSeq 𝒰 D a ∧ a 0 = b := by
  -- a state consists of a small set and of a realization of the limit type over this set
  let X := {p : Set 𝕄 × (γ → 𝕄) // SmallerThan κ p.1 ∧ L.RealizesLimit 𝒰 p.1 p.2}
  have step (p : X) : ∃ q : X, q.1.1 = p.1.1 ∪ range p.1.2 := by
    obtain ⟨⟨S, x⟩, hS, hx⟩ := p
    obtain ⟨y, hy⟩ := exists_realizesLimit L 𝒰 (S ∪ range x)
    exact ⟨⟨(S ∪ range x, y), inferInstance, hy⟩, rfl⟩
  choose next hnext using step
  let s (n : ℕ) : X := n.rec ⟨(D, b), inferInstance, hb⟩ fun _ => next
  have hs (n : ℕ) : (s n).1.1 = D ∪ entries (fun n => (s n).1.2) (Iio n) := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [show s (n + 1) = next (s n) from rfl, hnext, ih, ← Order.succ_eq_add_one,
        Order.Iio_succ_eq_insert, entries_insert, union_assoc, union_comm (range _)]
  refine ⟨fun n => (s n).1.2, fun n => ?_, rfl⟩
  rw [← hs]
  exact (s n).2.2

namespace IsLimitSeq

variable {a a' : ℕ → γ → 𝕄}

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] in
theorem mono (h : L.IsLimitSeq 𝒰 D a) (hC : C ⊆ D) : L.IsLimitSeq 𝒰 C a := fun n =>
  (h n).mono (union_subset_union_left _ hC)

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- A subsequence of a Morley sequence of a limit type is also a Morley sequence of this type. -/
theorem comp_strictMono (h : L.IsLimitSeq 𝒰 D a) {f : ℕ → ℕ} (hf : StrictMono f) :
    L.IsLimitSeq 𝒰 D fun n => a (f n) := fun n => by
  refine (h (f n)).mono (union_subset_union_right D ?_)
  rw [entries_comp]
  exact entries_mono (image_subset_iff.2 fun i hi => hf hi)

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- An automorphism that fixes `D` maps the Morley sequences over `D` of the limit type of `𝒰` to
such sequences, if `𝒰` is concentrated on tuples from `D`. -/
theorem image_of_fixes (h : L.IsLimitSeq 𝒰 D a) (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ D)
    {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes D) : L.IsLimitSeq 𝒰 D fun i => σ ∘ a i := fun n => by
  have := (h n).image_of_fixes h𝒰 hσ
  rwa [image_union, hσ.image_eq, image_entries] at this

/-- Two Morley sequences of the same limit type are conjugate if `𝒰` is concentrated on tuples from
`D`. -/
theorem conjOver [SmallerThan κ D] [SmallerThan κ γ] (h : L.IsLimitSeq 𝒰 D a)
    (h' : L.IsLimitSeq 𝒰 D a') (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ D) :
    L.ConjOver D (fun p : ℕ × γ => a p.1 p.2) fun p => a' p.1 p.2 := by
  -- it suffices that the first `n` members of the two sequences are conjugate
  refine conjOver_prod_iff.2 (exists_fixes_of_forall_lt fun n => ?_)
  induction n with
  | zero => exact ⟨.refl L 𝕄, .refl D, by simp⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h₁⟩ := ih
    have h₂ := (h n).image_of_fixes h𝒰 hσ
    rw [image_union, hσ.image_eq, image_entries, entries_congr h₁] at h₂
    obtain ⟨τ, hτ, h₃⟩ := h₂.conjOver (h' n)
    refine ⟨τ.comp σ, (hτ.mono subset_union_left).comp hσ, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Equiv.comp_comp, h₁ i hi]
      exact hτ.comp_eq fun k => .inr (apply_mem_entries hi k)
    · exact h₃

/-- A Morley sequence of a limit type is indiscernible if `𝒰` is concentrated on tuples from `D`. -/
theorem isIndiscernibleSeq [SmallerThan κ D] [SmallerThan κ γ] (h : L.IsLimitSeq 𝒰 D a)
    (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ D) : L.IsIndiscernibleSeq D a := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_
  obtain ⟨g, hg, hgf⟩ := exists_strictMono_extend hf
  obtain ⟨g', hg', hgf'⟩ := exists_strictMono_extend hf'
  have key := ((h.comp_strictMono hg).conjOver (h.comp_strictMono hg') h𝒰).comp
    fun x : Fin n × γ => ((x.1 : ℕ), x.2)
  simpa only [Function.comp_def, hgf, hgf'] using key.sameTypeOver

end IsLimitSeq

end FirstOrder.Language
