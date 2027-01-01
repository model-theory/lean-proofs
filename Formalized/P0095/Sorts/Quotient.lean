module

public import Formalized.P0095.Arithmetic
public import Formalized.P0095.LocallyFiniteCut

/-!
# P0095: finite subsets of a field, with parameters in a structure

Let `M` be a structure. `Formalized.Common.DefinableMap` contains a calculus for sets `X` for which
it makes sense to say that an element of `X` depends definably on a tuple of elements of `M`
(`FirstOrder.Language.DefinableSpace`). Here we consider sets `X` of this kind that are quotients of
a power of `M` by a definable equivalence relation (`P0095.IsDefinableQuotient`). For them, the
calculus has the same rules as for `M` itself (`P0095.IsDefinableQuotient.const`,
`P0095.IsDefinableQuotient.eq`, `P0095.IsDefinableQuotient.exists_elem`,
`P0095.IsDefinableQuotient.forall_elem`, `P0095.IsDefinableQuotient.of_graph`): constant maps are
definable, the equality of two elements of `X` is a definable condition, and formulas may contain
quantifiers over the elements of `X`. The tactic `fun_prop` uses these rules. Definable means
definable with parameters in `M`.

Let `K` be a field that is a quotient of this kind, and let its addition and its multiplication be
definable (`P0095.DefinesRingOver`). With the rules above, the proofs of
`Formalized.P0095.Arithmetic` and of `Formalized.P0095.LocallyFinite` can be repeated for families
of subsets of `K` whose parameters are tuples of elements of `M` (`P0095.IsUniformlyDefinableOver`).
The facts about finite subsets of `K` that do not speak about definability are taken from the files
on cutting out finite sets.

* `P0095.isUniformlyDefinableOver_finite`: if some uniformly definable family of finite subsets of
  the infinite field `K` is cofinal, then the family of all finite subsets of `K` is uniformly
  definable. The proof treats locally finite fields and the other fields at the same time. A finite
  set `A` is contained in a member `T` of the family, and it is cut out from `T` by a fractional
  linear transformation and by another member `S`, or by the set of all `y ^ 2 + c * y` with `y` in
  `S` (`P0095.exists_mem_cutsOut_or`).
* `P0095.isDefinableSet_range_natCast`, `P0095.isDefinableSet_range_pow`: then the set of natural
  numbers, or the set of all powers of a transcendental element, is definable.
* `P0095.definesNatOver`: if `K` is not locally finite, then a structure that is isomorphic to
  `(ℕ, +, ·)` is definable, and its universe is a subset of `K`.

`Formalized.P0095.Sorts` states these results without the calculus.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Set

universe u v w

namespace P0095

/-! ### Definable quotients -/

section Quotient

open DefinableSpace

/-- The set `X`, for which definable maps to `X` make sense, is a *definable quotient* of a power of
the structure `M`: there is a definable map `π` from the `m`-tuples of elements of `M` onto `X`, and
a map `p` from tuples of elements of `M` to `X` is definable if and only if `p v = π t` is a
definable condition on the tuples `v` and `t`. For `p = π` this says that the equivalence relation
`π t = π t'` is definable. -/
class IsDefinableQuotient (L : Language.{u, v}) (M : Type w) [L.Structure M] (X : Type*)
    [DefinableSpace L M X] : Prop where
  /-- There is a map from tuples to `X` with these properties. -/
  exists_map : ∃ (m : ℕ) (π : (Fin m → M) → X), Function.Surjective π ∧ L.DefinableMap M π ∧
    ∀ {ι : Type} [Finite ι] (p : (ι → M) → X), IsPlot (L := L) (M := M) p ↔
      L.DefinableMap M fun v : (ι → M) × (Fin m → M) => p v.1 = π v.2

variable (L : Language.{u, v}) (M : Type w) [L.Structure M] (X : Type*) [DefinableSpace L M X]
  [IsDefinableQuotient L M X]

/-- A number `m` such that the definable quotient `X` is the image of the set of all `m`-tuples. -/
noncomputable def quotientDim : ℕ :=
  (IsDefinableQuotient.exists_map (L := L) (M := M) (X := X)).choose

/-- A definable map from the set of all tuples of a certain length onto the definable quotient `X`.
-/
noncomputable def quotientMap : (Fin (quotientDim L M X) → M) → X :=
  (IsDefinableQuotient.exists_map (L := L) (M := M) (X := X)).choose_spec.choose

/-- Every element of the quotient is represented by a tuple. -/
theorem quotientMap_surjective : Function.Surjective (quotientMap L M X) :=
  (IsDefinableQuotient.exists_map (L := L) (M := M) (X := X)).choose_spec.choose_spec.1

/-- The element that a tuple represents depends definably on the tuple. -/
@[fun_prop]
theorem definableMap_quotientMap : L.DefinableMap M (quotientMap L M X) :=
  (IsDefinableQuotient.exists_map (L := L) (M := M) (X := X)).choose_spec.choose_spec.2.1

/-- A map `p` from tuples to the quotient is definable if and only if it is a definable condition on
the tuples `v` and `t` that `t` represents `p v`. -/
theorem isPlot_iff_quotientMap {ι : Type} [Finite ι] (p : (ι → M) → X) :
    IsPlot (L := L) (M := M) p ↔
      L.DefinableMap M fun v : (ι → M) × (Fin (quotientDim L M X) → M) =>
        p v.1 = quotientMap L M X v.2 :=
  (IsDefinableQuotient.exists_map (L := L) (M := M) (X := X)).choose_spec.choose_spec.2.2 p

variable {L M X} {Y : Type*} [DefinableSpace L M Y]

/-- A map `f` to a definable quotient is definable if and only if it is a definable condition on `y`
and on a tuple `t` that `t` represents `f y`. -/
theorem definableMap_iff_quotientMap {f : Y → X} : L.DefinableMap M f ↔
    L.DefinableMap M fun p : Y × (Fin (quotientDim L M X) → M) =>
      f p.1 = quotientMap L M X p.2 := by
  constructor
  · intro hf ι _ q hq
    have h := (isPlot_iff_quotientMap L M X _).1 (hf ι _ hq.1)
    exact h ι (fun v => (v, (q v).2)) ⟨fun _ => Set.DefinableFun.proj L, hq.2⟩
  · intro hf ι _ q hq
    refine (isPlot_iff_quotientMap L M X _).2 ?_
    have hq' : L.DefinableMap M q := fun κ _ g hg => isPlot_comp hq hg
    exact hf.comp (g := fun v : (ι → M) × (Fin (quotientDim L M X) → M) => (q v.1, v.2))
      (by fun_prop)

namespace IsDefinableQuotient

/-- Constant maps are definable. -/
@[fun_prop]
theorem const (a : X) : L.DefinableMap M fun _ : Y => a := by
  obtain ⟨c, rfl⟩ := quotientMap_surjective L M X a
  fun_prop

/-- Constant families are definable. -/
@[fun_prop]
theorem const_tuple {I : Type*} (a : I → X) : L.DefinableMap M fun _ : Y => a :=
  .pi fun i => const (a i)

/-- The equality of two elements of `X` is a definable condition. -/
@[fun_prop]
theorem eq {f g : Y → X} (hf : L.DefinableMap M f) (hg : L.DefinableMap M g) :
    L.DefinableMap M fun y => f y = g y := by
  have key (y : Y) : f y = g y ↔ ∃ t, f y = quotientMap L M X t ∧ g y = quotientMap L M X t := by
    constructor
    · intro h
      obtain ⟨t, ht⟩ := quotientMap_surjective L M X (f y)
      exact ⟨t, ht.symm, h ▸ ht.symm⟩
    · rintro ⟨t, h, h'⟩
      exact h.trans h'.symm
  simp only [key]
  exact .exists_tuple ((definableMap_iff_quotientMap.1 hf).and (definableMap_iff_quotientMap.1 hg))

/-- Quantification over the elements of `X`. -/
@[fun_prop]
theorem exists_elem {P : Y → X → Prop} (hP : L.DefinableMap M fun p : Y × X => P p.1 p.2) :
    L.DefinableMap M fun y => ∃ x, P y x := by
  simp only [(quotientMap_surjective L M X).exists]
  exact .exists_tuple (hP.comp (g := fun p : Y × (Fin (quotientDim L M X) → M) =>
    (p.1, quotientMap L M X p.2)) (by fun_prop))

/-- Quantification over the elements of `X`. -/
@[fun_prop]
theorem forall_elem {P : Y → X → Prop} (hP : L.DefinableMap M fun p : Y × X => P p.1 p.2) :
    L.DefinableMap M fun y => ∀ x, P y x := by
  simpa using (exists_elem (P := fun y x => ¬P y x) hP.not).not

/-- A map to `X` is definable if its graph is definable. -/
theorem of_graph {f : Y → X} (hf : L.DefinableMap M fun p : Y × X => f p.1 = p.2) :
    L.DefinableMap M f :=
  definableMap_iff_quotientMap.2 (hf.comp (g := fun p : Y × (Fin (quotientDim L M X) → M) =>
    (p.1, quotientMap L M X p.2)) (by fun_prop))

end IsDefinableQuotient

end Quotient

/-! ### Rings -/

section Ring

/-- The addition and the multiplication of `K` are definable with parameters in the structure `M`.
Here `K` is a set for which definable maps make sense, and an operation is definable if its graph is
a definable set of triples. -/
class DefinesRingOver (L : Language.{u, v}) (M : Type w) [L.Structure M] (K : Type*) [Add K]
    [Mul K] [DefinableSpace L M K] : Prop where
  /-- The graph of the addition is definable. -/
  definable_add : L.DefinableMap M fun p : K × K × K => p.1 + p.2.1 = p.2.2
  /-- The graph of the multiplication is definable. -/
  definable_mul : L.DefinableMap M fun p : K × K × K => p.1 * p.2.1 = p.2.2

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {K : Type*} [DefinableSpace L M K]
  [IsDefinableQuotient L M K] {Y : Type*} [DefinableSpace L M Y] {f g : Y → K}

namespace DefinesRingOver

/-- The sum of two definable functions is definable. -/
@[fun_prop]
theorem add [Add K] [Mul K] [DefinesRingOver L M K] (hf : L.DefinableMap M f)
    (hg : L.DefinableMap M g) : L.DefinableMap M fun y => f y + g y :=
  IsDefinableQuotient.of_graph
    (definable_add.comp (g := fun p : Y × K => (f p.1, g p.1, p.2)) (by fun_prop))

/-- The product of two definable functions is definable. -/
@[fun_prop]
theorem mul [Add K] [Mul K] [DefinesRingOver L M K] (hf : L.DefinableMap M f)
    (hg : L.DefinableMap M g) : L.DefinableMap M fun y => f y * g y :=
  IsDefinableQuotient.of_graph
    (definable_mul.comp (g := fun p : Y × K => (f p.1, g p.1, p.2)) (by fun_prop))

/-- The powers of a definable function are definable. -/
@[fun_prop]
theorem pow [Ring K] [DefinesRingOver L M K] (hf : L.DefinableMap M f) (n : ℕ) :
    L.DefinableMap M fun y => f y ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using IsDefinableQuotient.const 1
  | succ n ih => simpa only [pow_succ] using mul ih hf

end DefinesRingOver

end Ring

/-! ### Uniformly definable families -/

section Families

/-- A family `𝓕` of subsets of `X` is *uniformly definable* over the structure `M` if its members
are the sets `Φ c`, where `c` runs through a definable set `Y` of tuples of elements of `M`, and
where the set `Φ c` depends definably on `c`. -/
def IsUniformlyDefinableOver (L : Language.{u, v}) (M : Type w) [L.Structure M] {X : Type*}
    [DefinableSpace L M X] (𝓕 : Set (Set X)) : Prop :=
  ∃ (n : ℕ) (Y : (Fin n → M) → Prop) (Φ : (Fin n → M) → Set X), L.DefinableMap M Y ∧
    L.DefinableMap M Φ ∧ ∀ S : Set X, S ∈ 𝓕 ↔ ∃ c, Y c ∧ S = Φ c

/-- Some family of finite subsets of `X` that is uniformly definable over the structure `M` is
*cofinal*: every finite subset of `X` is contained in a member of the family. -/
def HasCofinalFamilyOver (L : Language.{u, v}) (M : Type w) [L.Structure M] (X : Type*)
    [DefinableSpace L M X] : Prop :=
  ∃ 𝓕 : Set (Set X), IsUniformlyDefinableOver L M 𝓕 ∧ (∀ S ∈ 𝓕, S.Finite) ∧
    ∀ A : Set X, A.Finite → ∃ S ∈ 𝓕, A ⊆ S

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {X : Type*} [DefinableSpace L M X]
  [IsDefinableQuotient L M X]

/-- The parameters of a uniformly definable family may also contain elements of `X`, because they
can be replaced by tuples of elements of `M` that represent them. -/
theorem isUniformlyDefinableOver_of_definableMap {α β : Type} [Finite α] [Finite β]
    {Y : (α → M) × (β → X) → Prop} {Φ : (α → M) × (β → X) → Set X} (hY : L.DefinableMap M Y)
    (hΦ : L.DefinableMap M Φ) : IsUniformlyDefinableOver L M {S | ∃ c, Y c ∧ S = Φ c} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (α ⊕ β × Fin (quotientDim L M X))
  let r (c : Fin n → M) : (α → M) × (β → X) :=
    (fun a => c (e (.inl a)), fun b => quotientMap L M X fun i => c (e (.inr (b, i))))
  have hr : L.DefinableMap M r := by fun_prop
  have hr' : Function.Surjective r := by
    rintro ⟨a, b⟩
    choose t ht using fun j => quotientMap_surjective L M X (b j)
    exact ⟨fun i => Sum.elim a (fun p => t p.1 p.2) (e.symm i), by simp [r, ht]⟩
  refine ⟨n, fun c => Y (r c), fun c => Φ (r c), hY.comp hr, hΦ.comp hr, fun S => ?_⟩
  simp only [Set.mem_ofPred_eq, hr'.exists]

omit [IsDefinableQuotient L M X] in
/-- If the family of all finite subsets of `X` is uniformly definable over `M`, then the quantifier
"there is a finite subset `E` of `X`" preserves definability. -/
theorem definableMap_exists_finite_over (h : IsUniformlyDefinableOver L M {S : Set X | S.Finite})
    {Z : Type*} [DefinableSpace L M Z] {P : Z → Set X → Prop}
    (hP : L.DefinableMap M fun z : Z × Set X => P z.1 z.2) :
    L.DefinableMap M fun z => ∃ E : Set X, E.Finite ∧ P z E := by
  obtain ⟨n, Y, Φ, hY, hΦ, h⟩ := h
  have key (z : Z) : (∃ E : Set X, E.Finite ∧ P z E) ↔ ∃ c, Y c ∧ P z (Φ c) :=
    ⟨fun ⟨E, hE, hz⟩ => by
      obtain ⟨c, hc, rfl⟩ := (h E).1 hE
      exact ⟨c, hc, hz⟩, fun ⟨c, hc, hz⟩ => ⟨Φ c, (h _).2 ⟨c, hc, rfl⟩, hz⟩⟩
  simp only [key]
  exact .exists_tuple ((hY.comp .snd).and (hP.comp (.prodMk .fst (hΦ.comp .snd))))

/-- Suppose that the family of all finite subsets of `X` is uniformly definable over `M`. Let `s` be
a definable map from `X` to `X`, and let `e` be an element such that the elements `e`, `s e`,
`s (s e)`, … are distinct. Then the set of these elements is definable. An element `m` belongs to it
if and only if there is a finite set `E` that contains `e` and, for every `x` in `E` other than `m`,
also `s x`. -/
theorem definableMap_exists_iterate_over (h : IsUniformlyDefinableOver L M {S : Set X | S.Finite})
    {s : X → X} (hs : L.DefinableMap M s) {e : X} (he : Function.Injective fun n : ℕ => s^[n] e) :
    L.DefinableMap M fun m => ∃ n : ℕ, s^[n] e = m := by
  have key (m : X) : (∃ n : ℕ, s^[n] e = m) ↔
      ∃ E : Set X, E.Finite ∧ e ∈ E ∧ ∀ x, x ∈ E → x ≠ m → s x ∈ E := by
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨(fun k => s^[k] e) '' Iic n, (finite_Iic n).image _, ⟨0, by simp, rfl⟩, ?_⟩
      rintro _ ⟨k, hk, rfl⟩ hne
      exact ⟨k + 1, Nat.succ_le_of_lt (lt_of_le_of_ne hk fun h => hne (h ▸ rfl)),
        Function.iterate_succ_apply' s k e⟩
    · rintro ⟨E, hE, he₀, hstep⟩
      by_contra hm
      have hall (n : ℕ) : s^[n] e ∈ E := by
        induction n with
        | zero => exact he₀
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hstep _ ih fun h => hm ⟨n, h⟩
      exact infinite_range_of_injective he (hE.subset (range_subset_iff.2 hall))
  simp only [key]
  exact definableMap_exists_finite_over h (by fun_prop)

end Families

/-! ### All finite sets are uniformly definable -/

section Finite

/-- A field that is not locally finite is infinite. -/
theorem infinite_of_not_isLocallyFinite {K : Type*} [Field K] (hK : ¬IsLocallyFinite K) :
    Infinite K := by
  obtain ⟨X, hX⟩ := not_isLocallyFinite_iff.1 hK
  exact infinite_univ_iff.1 (hX.mono (subset_univ _))

/-- Let `𝒟` be a cofinal family of finite subsets of the infinite field `K`, and let `A ⊆ B` be
finite sets. Then `A` is cut out from `B` by a member `S` of `𝒟`, or by the set of all
`y ^ 2 + c * y` with `y` in `S`, for some element `c`. The second case is needed only for locally
finite fields. Definability plays no role here. -/
theorem exists_mem_cutsOut_or {K : Type*} [Field K] [DecidableEq K] [Infinite K]
    {𝒟 : Set (Finset K)} (h𝒟 : ∀ F : Finset K, ∃ S ∈ 𝒟, F ⊆ S) {A B : Finset K} (hAB : A ⊆ B) :
    ∃ S ∈ 𝒟, CutsOut S A B ∨ ∃ c : K, CutsOut (S.image fun y => y ^ 2 + c * y) A B := by
  by_cases hK : IsLocallyFinite K
  · obtain ⟨Ω, hΩ⟩ := exists_finset_forall_cutsOut_or hK B
    obtain ⟨S, hS, hΩS⟩ := h𝒟 Ω
    exact ⟨S, hS, hΩ S hΩS A hAB⟩
  · obtain ⟨S, hS, h⟩ := cutStatement_of_not_isLocallyFinite K hK 𝒟 h𝒟 A B hAB
    exact ⟨S, hS, .inl h⟩

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {K : Type*} [Field K]
  [DefinableSpace L M K] [IsDefinableQuotient L M K] [DefinesRingOver L M K]

/-- **All finite sets are uniformly definable.** Let `K` be an infinite field whose operations are
definable over the structure `M`. If some family of finite subsets of `K` that is uniformly
definable over `M` is cofinal, then the family of all finite subsets of `K` is uniformly definable
over `M`. -/
theorem isUniformlyDefinableOver_finite [Infinite K] (h : HasCofinalFamilyOver L M K) :
    IsUniformlyDefinableOver L M {S : Set K | S.Finite} := by
  classical
  obtain ⟨𝓕, ⟨n, Y, Φ, hY, hΦ, h𝓕⟩, hfin, hcof⟩ := h
  -- We consider the sets of all `x` in a member of the family that a fractional linear
  -- transformation `g` maps into another member `S`, or into the set of all `y ^ 2 + c * y` with
  -- `y` in `S`. The parameters are the two members, the coefficients of `g`, the element `c`, and
  -- an element that is zero in the first case and not zero in the second case.
  let Y' (w : (Fin n ⊕ Fin n → M) × (Fin 6 → K)) : Prop :=
    Y (fun i => w.1 (.inl i)) ∧ Y fun i => w.1 (.inr i)
  let Φ' (w : (Fin n ⊕ Fin n → M) × (Fin 6 → K)) : Set K :=
    {x | x ∈ Φ (fun i => w.1 (.inl i)) ∧ w.2 2 * x + w.2 3 ≠ 0 ∧
      ∃ z, z * (w.2 2 * x + w.2 3) = w.2 0 * x + w.2 1 ∧
        ((w.2 5 = 0 ∧ z ∈ Φ fun i => w.1 (.inr i)) ∨
          (w.2 5 ≠ 0 ∧ ∃ y, y ∈ Φ (fun i => w.1 (.inr i)) ∧ y ^ 2 + w.2 4 * y = z))}
  have hY' : L.DefinableMap M Y' := by fun_prop
  have hΦ' : L.DefinableMap M Φ' := by fun_prop
  convert isUniformlyDefinableOver_of_definableMap hY' hΦ' using 1
  ext A
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hA
    obtain ⟨T, hT, hAT⟩ := hcof A hA
    obtain ⟨y, hy, rfl⟩ := (h𝓕 T).1 hT
    obtain ⟨S, hS, h⟩ := exists_mem_cutsOut_or (𝒟 := {S | (S : Set K) ∈ 𝓕}) (fun F => by
        obtain ⟨S, hS, hFS⟩ := hcof F F.finite_toSet
        exact ⟨(hfin S hS).toFinset, by simpa using hS, fun x hx => by simpa using hFS hx⟩)
      (A := hA.toFinset) (B := (hfin _ hT).toFinset) (by simpa using hAT)
    obtain ⟨y', hy', hS'⟩ := (h𝓕 S).1 hS
    have hmem (x : K) : x ∈ S ↔ x ∈ Φ y' := by rw [← hS', Finset.mem_coe]
    rcases h with ⟨a, b, c₀, d, -, hpole, hiff⟩ | ⟨c, a, b, c₀, d, -, hpole, hiff⟩
    · simp only [Set.Finite.mem_toFinset, hmem] at hpole hiff
      refine ⟨(Sum.elim y y', ![a, b, c₀, d, 0, 0]), ⟨hy, hy'⟩, ?_⟩
      ext x
      simp only [Φ', Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val]
      constructor
      · intro hx
        exact ⟨hAT hx, hpole x (hAT hx), _, div_mul_cancel₀ _ (hpole x (hAT hx)),
          Or.inl ⟨by simp, (hiff x (hAT hx)).1 hx⟩⟩
      · rintro ⟨hx, hx', z, hz, ⟨-, hz'⟩ | ⟨h0, -⟩⟩
        · rwa [hiff x hx, ← (eq_div_iff hx').2 hz]
        · exact absurd rfl h0
    · simp only [Set.Finite.mem_toFinset, Finset.mem_image, hmem] at hpole hiff
      refine ⟨(Sum.elim y y', ![a, b, c₀, d, c, 1]), ⟨hy, hy'⟩, ?_⟩
      ext x
      simp only [Φ', Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val]
      constructor
      · intro hx
        obtain ⟨y₁, hy₁, hy₁'⟩ := (hiff x (hAT hx)).1 hx
        exact ⟨hAT hx, hpole x (hAT hx), _, div_mul_cancel₀ _ (hpole x (hAT hx)),
          Or.inr ⟨one_ne_zero, y₁, hy₁, hy₁'⟩⟩
      · rintro ⟨hx, hx', z, hz, ⟨h0, -⟩ | ⟨-, y₁, hy₁, hz'⟩⟩
        · exact absurd h0 one_ne_zero
        · rw [hiff x hx, ← (eq_div_iff hx').2 hz]
          exact ⟨y₁, hy₁, hz'⟩
  · rintro ⟨w, ⟨hw, -⟩, rfl⟩
    exact (hfin _ ((h𝓕 _).2 ⟨_, hw, rfl⟩)).subset fun x hx => hx.1

end Finite

/-! ### The natural numbers and the powers of an element -/

section Numbers

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {K : Type*} [Field K]
  [DefinableSpace L M K] [IsDefinableQuotient L M K] [DefinesRingOver L M K]

/-- Let `K` have characteristic zero, and suppose that the family of all finite subsets of `K` is
uniformly definable over `M`. Then the set of natural numbers is a definable subset of `K`. -/
theorem isDefinableSet_range_natCast [CharZero K]
    (h : IsUniformlyDefinableOver L M {S : Set K | S.Finite}) :
    L.IsDefinableSet M (range (Nat.cast : ℕ → K)) := by
  have hs (n : ℕ) : (fun x : K => x + 1)^[n] 0 = n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
  have hN := definableMap_exists_iterate_over h (s := fun x : K => x + 1) (by fun_prop) (e := 0)
    (by simpa only [hs] using Nat.cast_injective)
  simp only [hs] at hN
  exact hN

/-- Suppose that the family of all finite subsets of `K` is uniformly definable over `M`. If `θ` is
an element of `K` whose powers are distinct, then the set of these powers is definable. -/
theorem isDefinableSet_range_pow (h : IsUniformlyDefinableOver L M {S : Set K | S.Finite}) {θ : K}
    (hθ : Function.Injective fun n : ℕ => θ ^ n) :
    L.IsDefinableSet M (range fun n : ℕ => θ ^ n) := by
  have hs (n : ℕ) : (fun x : K => θ * x)^[n] 1 = θ ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']
  have hP := definableMap_exists_iterate_over h (s := fun x : K => θ * x) (by fun_prop) (e := 1)
    (by simpa only [hs] using hθ)
  simp only [hs] at hP
  exact hP

end Numbers

/-! ### Definable copies of the structure of the natural numbers -/

section Nat

/-- A structure that is isomorphic to `(ℕ, +, ·)` is definable over `M`, and its universe is a
subset of `X`: there is an injective map `e` from `ℕ` to `X` such that the image of `e` is
definable, and also the graphs of the two operations on the image that correspond to the addition
and the multiplication of natural numbers. -/
def DefinesNatOver (L : Language.{u, v}) (M : Type w) [L.Structure M] (X : Type*)
    [DefinableSpace L M X] : Prop :=
  ∃ e : ℕ → X, Function.Injective e ∧ L.IsDefinableSet M (range e) ∧
    L.IsDefinableSet M {v : Fin 3 → X | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a + b)} ∧
    L.IsDefinableSet M {v : Fin 3 → X | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a * b)}

/-- Let `e` be a map from `ℕ` to `X` with a definable image. If an operation on `ℕ` corresponds to
the restriction of a definable operation on `X`, then its graph is mapped to a definable set. -/
theorem isDefinableSet_graph_of_comp {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {X : Type*} [DefinableSpace L M X] [IsDefinableQuotient L M X] {e : ℕ → X}
    (he : L.IsDefinableSet M (range e)) {op : ℕ → ℕ → ℕ} {op' : X → X → X}
    (hop' : L.DefinableMap M fun p : X × X => op' p.1 p.2)
    (h : ∀ a b, e (op a b) = op' (e a) (e b)) : L.IsDefinableSet M
      {v : Fin 3 → X | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (op a b)} := by
  have key : {v : Fin 3 → X | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (op a b)} =
      {v : Fin 3 → X | v 0 ∈ range e ∧ v 1 ∈ range e ∧ v 2 = op' (v 0) (v 1)} := by
    ext v
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      exact ⟨⟨a, ha.symm⟩, ⟨b, hb.symm⟩, by rw [hab, h, ha, hb]⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
      exact ⟨a, b, ha.symm, hb.symm, by rw [hab, ← ha, ← hb, h]⟩
  rw [key]
  have h₁ : L.DefinableMap M fun v : Fin 3 → X => op' (v 0) (v 1) :=
    hop'.comp (g := fun v : Fin 3 → X => (v 0, v 1)) (by fun_prop)
  have h₂ : L.DefinableMap M fun x : X => x ∈ range e := he
  have h₃ (i : Fin 3) : L.DefinableMap M fun v : Fin 3 → X => v i ∈ range e :=
    h₂.comp (g := fun v : Fin 3 → X => v i) (by fun_prop)
  exact ((h₃ 0).and ((h₃ 1).and (by fun_prop)) :
    L.DefinableMap M fun v : Fin 3 → X => v 0 ∈ range e ∧ v 1 ∈ range e ∧ v 2 = op' (v 0) (v 1))

/-- The set `E` records the computation of `0 * a`, `1 * a`, …, `b * a` with the result `z`, if
`u = θ ^ a`, `v = θ ^ b` and if `P` is the set of all powers of `θ`. The element `x ^ 2 + θ * y ^ 2`
encodes the pair of the powers `x` and `y` of `θ`. -/
def IsRecord {K : Type*} [Field K] (P : Set K) (θ : K) (E : Set K) (u v z : K) : Prop :=
  1 ^ 2 + θ * 1 ^ 2 ∈ E ∧
    (∀ x y, x ∈ P → y ∈ P → x ^ 2 + θ * y ^ 2 ∈ E → x ≠ v →
      (θ * x) ^ 2 + θ * (u * y) ^ 2 ∈ E) ∧
    (∀ x y y', x ∈ P → y ∈ P → y' ∈ P → x ^ 2 + θ * y ^ 2 ∈ E → x ^ 2 + θ * y' ^ 2 ∈ E → y = y') ∧
    v ^ 2 + θ * z ^ 2 ∈ E

/-- The power `z` of the transcendental element `θ` is equal to `θ ^ (a * b)` if and only if some
finite set records a computation of this product with the result `z`. -/
theorem eq_pow_mul_iff_exists_isRecord {K : Type*} [Field K] {k : Subfield K} {θ : K}
    (hθ : Transcendental k θ) (a b : ℕ) {z : K} (hz : z ∈ range fun n : ℕ => θ ^ n) :
    z = θ ^ (a * b) ↔ ∃ E : Set K, E.Finite ∧
      IsRecord (range fun n : ℕ => θ ^ n) θ E (θ ^ a) (θ ^ b) z := by
  have hinj := injective_pow_of_transcendental hθ
  constructor
  · rintro rfl
    refine ⟨(fun i => (θ ^ i) ^ 2 + θ * (θ ^ (i * a)) ^ 2) '' Iic b, (finite_Iic b).image _,
      ⟨0, by simp, by simp⟩, ?_, ?_, ⟨b, by simp, by simp only [mul_comm b a]⟩⟩
    · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, hk, hkij⟩ hne
      obtain ⟨rfl, rfl⟩ := pairing_injective hθ hkij
      have hlt : k < b := lt_of_le_of_ne hk fun h => hne (h ▸ rfl)
      exact ⟨k + 1, hlt, by ring⟩
    · rintro _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨j', rfl⟩ ⟨k, -, hk⟩ ⟨k', -, hk'⟩
      obtain ⟨rfl, rfl⟩ := pairing_injective hθ hk
      obtain ⟨rfl, rfl⟩ := pairing_injective hθ hk'
      rfl
  · rintro ⟨E, -, h₀, hstep, huniq, hz'⟩
    have hall (i : ℕ) (hi : i ≤ b) : (θ ^ i) ^ 2 + θ * (θ ^ (i * a)) ^ 2 ∈ E := by
      induction i with
      | zero => simpa using h₀
      | succ i ih =>
        have hi' := hstep _ _ ⟨i, rfl⟩ ⟨i * a, rfl⟩ (ih (Nat.le_of_succ_le hi))
          fun h => (Nat.lt_of_succ_le hi).ne (hinj h)
        convert hi' using 1
        ring
    rw [mul_comm a b]
    exact huniq _ _ _ ⟨b, rfl⟩ hz ⟨b * a, rfl⟩ hz' (hall b le_rfl)

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {K : Type*} [Field K]
  [DefinableSpace L M K] [IsDefinableQuotient L M K] [DefinesRingOver L M K]

/-- Let `K` have characteristic zero, and suppose that the family of all finite subsets of `K` is
uniformly definable over `M`. Then the natural numbers with the restrictions of the field operations
are a definable structure. -/
theorem definesNatOver_of_charZero [CharZero K]
    (h : IsUniformlyDefinableOver L M {S : Set K | S.Finite}) : DefinesNatOver L M K :=
  ⟨Nat.cast, Nat.cast_injective, isDefinableSet_range_natCast h,
    isDefinableSet_graph_of_comp (isDefinableSet_range_natCast h) (by fun_prop) Nat.cast_add,
    isDefinableSet_graph_of_comp (isDefinableSet_range_natCast h) (by fun_prop) Nat.cast_mul⟩

/-- Let `θ` be an element of `K` that is transcendental over a subfield, and suppose that the family
of all finite subsets of `K` is uniformly definable over `M`. Then a structure that is isomorphic to
`(ℕ, +, ·)` is definable over `M`. The power `θ ^ n` stands for the number `n`. The addition of
numbers is the multiplication of `K`, and the multiplication of numbers is defined by means of
finite sets that record a computation. -/
theorem definesNatOver_of_transcendental {k : Subfield K} {θ : K} (hθ : Transcendental k θ)
    (h : IsUniformlyDefinableOver L M {S : Set K | S.Finite}) : DefinesNatOver L M K := by
  have hinj := injective_pow_of_transcendental hθ
  have hP := isDefinableSet_range_pow h hinj
  refine ⟨fun n => θ ^ n, hinj, hP,
    isDefinableSet_graph_of_comp hP (op' := fun x y => x * y) (by fun_prop) (pow_add θ), ?_⟩
  have key (v : Fin 3 → K) : (∃ a b : ℕ, v 0 = θ ^ a ∧ v 1 = θ ^ b ∧ v 2 = θ ^ (a * b)) ↔
      v 0 ∈ (range fun n : ℕ => θ ^ n) ∧ v 1 ∈ (range fun n : ℕ => θ ^ n) ∧
        v 2 ∈ (range fun n : ℕ => θ ^ n) ∧ ∃ E : Set K, E.Finite ∧
          IsRecord (range fun n : ℕ => θ ^ n) θ E (v 0) (v 1) (v 2) := by
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      refine ⟨⟨a, ha.symm⟩, ⟨b, hb.symm⟩, ⟨a * b, hab.symm⟩, ?_⟩
      rw [ha, hb]
      exact (eq_pow_mul_iff_exists_isRecord hθ a b ⟨a * b, hab.symm⟩).1 hab
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hz, hE⟩
      rw [← ha, ← hb] at hE
      exact ⟨a, b, ha.symm, hb.symm, (eq_pow_mul_iff_exists_isRecord hθ a b hz).2 hE⟩
  simp only [key]
  generalize (range fun n : ℕ => θ ^ n) = P at hP
  have hC : L.DefinableMap M fun v : Fin 3 → K =>
      ∃ E : Set K, E.Finite ∧ IsRecord P θ E (v 0) (v 1) (v 2) :=
    definableMap_exists_finite_over h
      (P := fun (v : Fin 3 → K) E => IsRecord P θ E (v 0) (v 1) (v 2)) (by
        unfold IsRecord
        fun_prop (disch := assumption))
  change L.DefinableMap M fun v : Fin 3 → K => v 0 ∈ P ∧ v 1 ∈ P ∧ v 2 ∈ P ∧
    ∃ E : Set K, E.Finite ∧ IsRecord P θ E (v 0) (v 1) (v 2)
  fun_prop (disch := assumption)

/-- Let `K` be a field that is not locally finite, and suppose that the family of all finite subsets
of `K` is uniformly definable over `M`. Then a structure that is isomorphic to `(ℕ, +, ·)` is
definable over `M`, and its universe is a subset of `K`. -/
theorem definesNatOver (hK : ¬IsLocallyFinite K)
    (h : IsUniformlyDefinableOver L M {S : Set K | S.Finite}) : DefinesNatOver L M K := by
  rcases charZero_or_exists_transcendental hK with _ | ⟨θ, hθ⟩
  · exact definesNatOver_of_charZero h
  · exact definesNatOver_of_transcendental hθ h

end Nat

end P0095
