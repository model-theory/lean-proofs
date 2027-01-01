module

public import Formalized.P0095.Sorts
public import Formalized.P0095.Sorts.Coding

/-!
# P0095: cofinal families and arithmetic, for a field that is one of several sorts

Let `M` be a structure with several sorts (`P0095.ManySorted`), and let one of its sorts be a field
`K` whose operations are definable in `M`. The paper *Minimal fields are algebraically closed* says
then that `M` contains the field `K`. This file states the theorem on cofinal families and
arithmetic in this form. Definable always means definable in the structure with several sorts, with
parameters, and no structure with one sort occurs in the statements. There may be infinitely many
sorts.

* `P0095.ManySorted.DefinesRing`, `P0095.ManySorted.IsUniformlyDefinable`,
  `P0095.ManySorted.HasCofinalFamily`, `P0095.ManySorted.DefinesNat`: the notions of the paper for
  one of the sorts. The parameters of a uniformly definable family are tuples of elements of given
  sorts.
* `P0095.ManySorted.DefinesRing.arithmetic_of_hasCofinalFamily`: suppose that `K` is not locally
  finite and that some uniformly definable family of finite subsets of `K` is cofinal. Then the
  family of all finite subsets of `K` is uniformly definable. In characteristic zero the set of
  natural numbers is definable, and for every element that is transcendental over the prime field
  the set of its powers is definable. A structure that is isomorphic to `(ℕ, +, ·)` is definable,
  and its universe is a subset of `K`.
* `P0095.ManySorted.DefinesRing.isUniformlyDefinable_finite_of_infinite`: the first of these
  statements holds for all infinite fields `K`.

The undecidability of the theory is not repeated here, because this would need a definition of
formulas with several sorts. It follows from the theorem for one sort
(`P0095.IsDefinableRing.isUndecidable_completeTheory`). The paper considers a finite part of the
language, and so there are only finitely many sorts. Then an algorithm translates every sentence
about the disjoint union into a sentence with several sorts that says the same about `M`: a
quantifier over the disjoint union is replaced by one quantifier for each sort.

## The proof

The theorems follow from the theorems in `Formalized.P0095.Sorts` for the structure with one sort
that codes the given structure (`Formalized.P0095.Sorts.Coding`).

* *Families.* A uniformly definable family of subsets of `K` is also uniformly definable in the
  structure with one sort (`P0095.ManySorted.IsUniformlyDefinable.image_incl`). In the other
  direction, the parameters of a family in the structure with one sort may be tuples `c` with
  entries in different sorts. If there are only finitely many sorts, then there are finitely many
  possibilities for the sorts of the entries of `c`. We take as new parameters one tuple for each
  possibility that occurs, and an element of `K` that says which of these tuples is used
  (`P0095.ManySorted.isUniformlyDefinable_finite_of_total`).
* *Infinitely many sorts.* Only finitely many sorts occur in the definitions of the field operations
  and of the given family. So the theorems follow from the case of finitely many sorts, applied to a
  part of the structure (`P0095.ManySorted.DefinesRing.exists_restrict`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0095.ManySorted

variable {I : Type u} (M : ManySorted.{u, v, w} I)

/-! ### The notions of the paper for one of the sorts -/

variable (j : I)

/-- A subset `S` of the sort `j` is definable in `M` with parameters. -/
def Definable₁ (S : Set (M.S j)) : Prop := M.Definable (fun _ : Fin 1 => j) {v | v 0 ∈ S}

/-- The addition and the multiplication of the sort `j` are definable in `M`. If the sort is a field
`K`, then the paper says that the structure `M` *contains* the field `K`. -/
structure DefinesRing [Add (M.S j)] [Mul (M.S j)] : Prop where
  /-- The graph of the addition is definable. -/
  definable_add : M.Definable (fun _ : Fin 3 => j) {v | v 0 + v 1 = v 2}
  /-- The graph of the multiplication is definable. -/
  definable_mul : M.Definable (fun _ : Fin 3 => j) {v | v 0 * v 1 = v 2}

variable {j} in
/-- The tuple `(x, c)`, where `x` is an element of the sort `j` and `c` is a tuple of elements of
the sorts `τ b`. The index `none` belongs to the entry `x`. -/
def pair {β : Type} {τ : β → I} (x : M.S j) (c : ∀ b, M.S (τ b)) :
    ∀ o : Option β, M.S (o.elim j τ) :=
  fun o => Option.rec (motive := fun o => M.S (o.elim j τ)) x c o

/-- A family `𝓕` of subsets of the sort `j` is *uniformly definable* in `M` if there are a definable
set `Y` of tuples `c`, whose entries `c b` are elements of given sorts `τ b`, and a definable set
`Φ` of tuples `(x, c)`, where `x` is an element of the sort `j`, such that the members of `𝓕` are
the sets `{x | (x, c) ∈ Φ}` for the tuples `c` in `Y`. In other words, the members of `𝓕` are the
sets that a formula `φ(x, c)` defines, where `c` runs through a definable set of tuples. -/
def IsUniformlyDefinable (𝓕 : Set (Set (M.S j))) : Prop :=
  ∃ (β : Type) (_ : Finite β) (τ : β → I) (Y : Set (∀ b, M.S (τ b)))
    (Φ : Set (∀ o : Option β, M.S (o.elim j τ))), M.Definable τ Y ∧
      M.Definable (fun o : Option β => o.elim j τ) Φ ∧
        ∀ S, S ∈ 𝓕 ↔ ∃ c ∈ Y, S = {x | M.pair x c ∈ Φ}

/-- Some uniformly definable family of finite subsets of the sort `j` is *cofinal*: every finite
subset of this sort is contained in a member of the family. -/
def HasCofinalFamily : Prop :=
  ∃ 𝓕 : Set (Set (M.S j)), M.IsUniformlyDefinable j 𝓕 ∧ (∀ S ∈ 𝓕, S.Finite) ∧
    ∀ A : Set (M.S j), A.Finite → ∃ S ∈ 𝓕, A ⊆ S

/-- A structure that is isomorphic to `(ℕ, +, ·)` is definable in `M`, and its universe is a
definable subset of the sort `j`. -/
def DefinesNat : Prop :=
  ∃ e : ℕ → M.S j, Function.Injective e ∧ M.Definable₁ j (range e) ∧
    M.Definable (fun _ : Fin 3 => j) {v | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a + b)} ∧
    M.Definable (fun _ : Fin 3 => j) {v | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (a * b)}

/-- The inclusion of the sort `j` in the disjoint union of all sorts. -/
def incl (x : M.S j) : M.Total := ⟨j, x⟩

variable {M} {j}

/-- The inclusion of a sort is injective. -/
theorem incl_injective : Function.Injective (M.incl j) := sigma_mk_injective

/-! ### A field that is one of finitely many sorts -/

section FinitelyManySorts

/-- If the operations of the sort `j` are definable in the structure with several sorts, then the
inclusion identifies this sort with a definable ring in the structure with one sort. -/
theorem DefinesRing.isDefinableRing [Add (M.S j)] [Mul (M.S j)] (hj : M.DefinesRing j) :
    IsDefinableRing M.language (M.incl j) := by
  have key (op : M.S j → M.S j → M.S j) :
      M.code (fun _ : Fin 3 => j) '' {v | op (v 0) (v 1) = v 2} = {x : Fin 3 → M.Total | ∃ a b,
        x 0 = M.incl j a ∧ x 1 = M.incl j b ∧ x 2 = M.incl j (op a b)} := by
    ext x
    constructor
    · rintro ⟨v, hv : op (v 0) (v 1) = v 2, rfl⟩
      exact ⟨v 0, v 1, rfl, rfl, by rw [hv]; rfl⟩
    · rintro ⟨a, b, h₀, h₁, h₂⟩
      refine ⟨![a, b, op a b], rfl, funext fun k => ?_⟩
      fin_cases k
      exacts [h₀.symm, h₁.symm, h₂.symm]
  refine ⟨incl_injective, ?_, key (· + ·) ▸ hj.definable_add.image_code,
    key (· * ·) ▸ hj.definable_mul.image_code⟩
  rw [show range (M.incl j) = {x : M.Total | x.1 = j} from range_sigmaMk j]
  exact definableMap_iff_definable₁.1 (definableMap_sort j)

/-- If a family of subsets of the sort `j` is uniformly definable in the structure with several
sorts, then the images of these sets form a uniformly definable family in the structure with one
sort. -/
theorem IsUniformlyDefinable.image_incl {𝓕 : Set (Set (M.S j))} (h : M.IsUniformlyDefinable j 𝓕) :
    P0095.IsUniformlyDefinable M.language (image (M.incl j) '' 𝓕) := by
  obtain ⟨β, _, τ, Y, Φ, hY, hΦ, h⟩ := h
  have hY' := definableMap_iff_definable.2 hY.image_code
  have hΦ' := definableMap_iff_definable.2 hΦ.image_code
  have key (c : ∀ b, M.S (τ b)) : {a : M.Total | (fun o : Option β => o.elim a (M.code τ c)) ∈
      M.code (fun o : Option β => o.elim j τ) '' Φ} = M.incl j '' {x | M.pair x c ∈ Φ} := by
    ext a
    constructor
    · rintro ⟨u, hu, h⟩
      refine ⟨u none, ?_, congrFun h none⟩
      have hc : u = M.pair (u none) c := by
        funext o
        rcases o with _ | b
        · rfl
        · exact sigma_mk_injective
            (congrFun h (some b) : (⟨τ b, u (some b)⟩ : M.Total) = ⟨τ b, c b⟩)
      exact (hc ▸ hu : M.pair (u none) c ∈ Φ)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, funext fun o => by rcases o with _ | b <;> rfl⟩
  convert isUniformlyDefinable_of_definableMap (L := M.language) (M := M.Total) (α := β)
    (Y := fun x => x ∈ M.code τ '' Y) (Φ := fun x => {a : M.Total |
      (fun o : Option β => o.elim a x) ∈ M.code (fun o : Option β => o.elim j τ) '' Φ}) hY'
      (.ofPred (hΦ'.comp (.pi fun o => by
        rcases o with _ | b
        · exact .snd
        · exact (DefinableMap.apply b).comp .fst))) using 1
  ext S
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (h A).1 hA
    exact ⟨_, ⟨c, hc, rfl⟩, (key c).symm⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, (h _).2 ⟨c, hc, rfl⟩, (key c).symm⟩

/-- A cofinal family of finite subsets of the sort `j` gives a cofinal family of finite subsets of
its image in the structure with one sort. -/
theorem HasCofinalFamily.hasCofinalFamilyOn (h : M.HasCofinalFamily j) :
    HasCofinalFamilyOn M.language (range (M.incl j)) := by
  obtain ⟨𝓕, h𝓕, hfin, hcof⟩ := h
  refine ⟨_, h𝓕.image_incl, ?_, fun A hA hAj => ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact ⟨(hfin S hS).image _, image_subset_range _ _⟩
  · obtain ⟨S, hS, h⟩ := hcof _ (hA.preimage incl_injective.injOn)
    exact ⟨_, ⟨S, hS, rfl⟩, by rw [← image_preimage_eq_of_subset hAj]; exact image_mono h⟩

/-- Suppose that there are only finitely many sorts, that the sort `j` is infinite and that the
family of all finite subsets of this sort is uniformly definable in the structure with one sort. The
parameters of this family may be tuples with entries in any sorts. Then the family of all finite
subsets of the sort `j` is uniformly definable in the structure with several sorts. -/
theorem isUniformlyDefinable_finite_of_total [Finite I] [Infinite (M.S j)]
    (h : P0095.IsUniformlyDefinable M.language
      {S : Set M.Total | S.Finite ∧ S ⊆ range (M.incl j)}) :
    M.IsUniformlyDefinable j {S | S.Finite} := by
  classical
  obtain ⟨n, Y, Φ, hY, hΦ, h⟩ := h
  -- There are finitely many possibilities `t i` for the sorts of the entries of a tuple in `Y`.
  obtain ⟨m, t, ht, ht'⟩ : ∃ (m : ℕ) (t : Fin m → Fin n → I),
      (∀ i, ∃ d : ∀ k, M.S (t i k), M.code (t i) d ∈ Y) ∧
        ∀ c ∈ Y, ∃ i, ∃ d : ∀ k, M.S (t i k), M.code (t i) d = c := by
    obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin
      {s : Fin n → I // ∃ d : ∀ k, M.S (s k), M.code s d ∈ Y}
    refine ⟨m, fun i => (ε.symm i).1, fun i => (ε.symm i).2, fun c hc => ?_⟩
    have hs := congrArg Subtype.val (ε.symm_apply_apply ⟨fun k => (c k).1, fun k => (c k).2, hc⟩)
    refine ⟨ε ⟨fun k => (c k).1, fun k => (c k).2, hc⟩, ?_⟩
    dsimp only at hs ⊢
    generalize (ε.symm _).1 = s at hs ⊢
    subst hs
    exact ⟨fun k => (c k).2, rfl⟩
  choose d hd using ht
  -- The element `κ i` of the sort `j` says that the parameters with the sorts `t i` are used.
  let κ : Fin m → M.S j := fun i => Infinite.natEmbedding (M.S j) i
  have hκ : Function.Injective κ := (Infinite.natEmbedding (M.S j)).injective.comp Fin.val_injective
  -- The new parameters are an element of the sort `j` and, for each `i`, a tuple with sorts `t i`.
  let τ : Option (Fin m × Fin n) → I := fun o => o.elim j fun p => t p.1 p.2
  have hY₁ := definableMap_iff_definable.2 hY
  have hΦ₁ := definableMap_iff_definable.2 hΦ
  have hY₂ : (univ : Set M.Total).Definable M.language {x : Option (Fin m × Fin n) → M.Total |
      (∀ i, (fun k => x (some (i, k))) ∈ Y) ∧ ∃ i, x none = M.incl j (κ i)} := by
    refine definableMap_iff_definable.1 (.and (.forall_finite fun i => hY₁.comp
      (.pi fun k => .apply _)) (.exists_finite fun i => ?_))
    exact .eq (.apply none) (.const _)
  have hΦ₂ : (univ : Set M.Total).Definable M.language
      {x : Option (Option (Fin m × Fin n)) → M.Total | ∃ i, x (some none) = M.incl j (κ i) ∧
        Matrix.vecCons (x none) (fun k => x (some (some (i, k)))) ∈ Φ} := by
    refine definableMap_iff_definable.1 (.exists_finite fun i => .and ?_ (hΦ₁.comp
      (.vecCons (.apply none) (.pi fun k => .apply _))))
    exact .eq (.apply (some none)) (.const _)
  refine ⟨Option (Fin m × Fin n), inferInstance, τ, _, _, definable_of_definable τ hY₂,
    definable_of_definable (fun o : Option (Option (Fin m × Fin n)) => o.elim j τ) hΦ₂,
      fun A => ⟨fun hA => ?_, ?_⟩⟩
  · obtain ⟨c, hc, hAc⟩ := (h (M.incl j '' A)).1 ⟨hA.image _, image_subset_range _ _⟩
    obtain ⟨i₀, d₀, rfl⟩ := ht' c hc
    let d' : ∀ i, ∀ k, M.S (t i k) := Function.update d i₀ d₀
    have hd₀ : d' i₀ = d₀ := Function.update_self ..
    refine ⟨fun o => Option.rec (motive := fun o => M.S (τ o)) (κ i₀) (fun p => d' p.1 p.2) o,
      ⟨fun i => ?_, i₀, rfl⟩, ?_⟩
    · change M.code (t i) (d' i) ∈ Y
      by_cases hi : i = i₀
      · subst hi
        rwa [hd₀]
      · rw [show d' i = d i from Function.update_of_ne hi ..]
        exact hd i
    · ext x
      have hx : x ∈ A ↔ Matrix.vecCons (M.incl j x) (M.code (t i₀) d₀) ∈ Φ :=
        incl_injective.mem_set_image.symm.trans (Set.ext_iff.1 hAc (M.incl j x))
      rw [← hd₀] at hx
      refine hx.trans ⟨fun hx => ⟨i₀, rfl, hx⟩, ?_⟩
      rintro ⟨i, hi, hx⟩
      obtain rfl : i₀ = i := hκ (incl_injective hi)
      exact hx
  · rintro ⟨c, ⟨hc, i, hi⟩, rfl⟩
    refine (((h _).2 ⟨_, hc i, rfl⟩).1.preimage (incl_injective (M := M) (j := j)).injOn).subset ?_
    rintro x ⟨i', hi', hx⟩
    obtain rfl : i = i' := hκ (incl_injective (hi.symm.trans hi'))
    exact hx

/-- The theorem on cofinal families and arithmetic for a field that is one of finitely many sorts.
-/
theorem DefinesRing.arithmetic_of_finite [Finite I] [Field (M.S j)] (hj : M.DefinesRing j)
    (hK : ¬IsLocallyFinite (M.S j)) (h : M.HasCofinalFamily j) :
    M.IsUniformlyDefinable j {S | S.Finite} ∧
      ((CharZero (M.S j) → M.Definable₁ j (range (Nat.cast : ℕ → M.S j))) ∧
        ∀ θ : M.S j, Transcendental (⊥ : Subfield (M.S j)) θ →
          M.Definable₁ j (range fun n : ℕ => θ ^ n)) ∧
      M.DefinesNat j := by
  have := infinite_of_not_isLocallyFinite hK
  have he := hj.isDefinableRing
  -- We regard the sort `j` as an interpretable field, because then the copy of `(ℕ, +, ·)` lies in
  -- this sort.
  obtain ⟨-, ⟨h₂, h₃⟩, e, he', hr, hadd, hmul⟩ := he.definesRing.arithmetic_of_hasCofinalFamily hK
    (he.hasCofinalFamily h.hasCofinalFamilyOn)
  have hone {S : Set (M.S j)} (hS : he.sort.Definable₁ S) : M.Definable₁ j S := by
    change M.Definable (fun _ : Fin 1 => j) {v | v 0 ∈ S}
    convert definable_of_definable (fun _ : Fin 1 => j)
      ((ImaginarySort.definable₁_ofInjective_iff _ _).1 hS) using 1
    ext v
    exact incl_injective.mem_set_image.symm
  have hthree {S : Set (Fin 3 → M.S j)} (hS : he.sort.Definable S) :
      M.Definable (fun _ : Fin 3 => j) S := by
    convert definable_of_definable (fun _ : Fin 3 => j)
      ((ImaginarySort.definable_ofInjective_iff _ _).1 hS) using 1
    ext v
    refine ⟨fun hv => ⟨v, hv, rfl⟩, ?_⟩
    rintro ⟨x, hx, h⟩
    obtain rfl : v = x := funext fun k => incl_injective (congrFun h k)
    exact hx
  exact ⟨isUniformlyDefinable_finite_of_total
    (he.arithmetic_of_hasCofinalFamilyOn hK h.hasCofinalFamilyOn).1,
      ⟨fun h => hone (h₂ h), fun θ hθ => hone (h₃ θ hθ)⟩, e, he', hone hr, hthree hadd, hthree hmul⟩

end FinitelyManySorts

/-! ### Infinitely many sorts -/

section Restrict

/-- A family that is uniformly definable in a part of the structure is uniformly definable in the
structure. -/
theorem IsUniformlyDefinable.of_restrict {F : Set I} (hj : j ∈ F) {𝓕 : Set (Set (M.S j))}
    (h : (M.restrict F).IsUniformlyDefinable ⟨j, hj⟩ 𝓕) : M.IsUniformlyDefinable j 𝓕 := by
  obtain ⟨β, hβ, τ, Y, Φ, hY, hΦ, h⟩ := h
  refine ⟨β, hβ, fun b => τ b, Y, {u | (M.restrict F).pair (j := ⟨j, hj⟩) (τ := τ) (u none)
    (fun b => u (some b)) ∈ Φ}, hY.of_restrict, hΦ.of_restrict.congr (funext fun o => ?_)
      fun v v' hv => ?_, h⟩
  · rcases o with _ | b <;> rfl
  · change v ∈ Φ ↔ (M.restrict F).pair (j := ⟨j, hj⟩) (τ := τ) (v' none)
      (fun b => v' (some b)) ∈ Φ
    refine iff_of_eq (congrArg (· ∈ Φ) (funext fun o => ?_))
    rcases o with _ | b
    · exact eq_of_heq (hv none)
    · exact eq_of_heq (hv (some b))

/-- Only finitely many sorts occur in the definition of a uniformly definable family. -/
theorem IsUniformlyDefinable.exists_restrict {𝓕 : Set (Set (M.S j))}
    (h : M.IsUniformlyDefinable j 𝓕) : ∃ F₀ : Set I, F₀.Finite ∧ ∀ F : Set I, F₀ ⊆ F →
      ∀ hj : j ∈ F, (M.restrict F).IsUniformlyDefinable ⟨j, hj⟩ 𝓕 := by
  obtain ⟨β, hβ, τ, Y, Φ, hY, hΦ, h⟩ := h
  obtain ⟨F₁, hF₁, h₁⟩ := hY.exists_restrict
  obtain ⟨F₂, hF₂, h₂⟩ := hΦ.exists_restrict
  refine ⟨F₁ ∪ F₂ ∪ range τ, (hF₁.union hF₂).union (finite_range τ), fun F hF hj => ?_⟩
  have hτ (b) : τ b ∈ F := hF (.inr ⟨b, rfl⟩)
  have hτ' (o : Option β) : o.elim j τ ∈ F := by
    rcases o with _ | b
    exacts [hj, hτ b]
  refine ⟨β, hβ, fun b => ⟨τ b, hτ b⟩, Y, {u | M.pair (j := j) (τ := τ) (u none)
    (fun b => u (some b)) ∈ Φ}, h₁ F (fun x hx => hF (.inl (.inl hx))) hτ,
      (h₂ F (fun x hx => hF (.inl (.inr hx))) hτ').congr (funext fun o => ?_) fun v v' hv => ?_, h⟩
  · rcases o with _ | b <;> rfl
  · change v ∈ Φ ↔ M.pair (j := j) (τ := τ) (v' none) (fun b => v' (some b)) ∈ Φ
    refine iff_of_eq (congrArg (· ∈ Φ) (funext fun o => ?_))
    rcases o with _ | b
    · exact eq_of_heq (hv none)
    · exact eq_of_heq (hv (some b))

/-- If the operations of the sort `j` are definable and if some uniformly definable family of finite
subsets of this sort is cofinal, then this is true in a part of the structure with only finitely
many sorts. -/
theorem DefinesRing.exists_restrict [Add (M.S j)] [Mul (M.S j)] (hj : M.DefinesRing j)
    (h : M.HasCofinalFamily j) : ∃ F : Set I, F.Finite ∧ ∃ hF : j ∈ F,
      letI : Add ((M.restrict F).S ⟨j, hF⟩) := inferInstanceAs (Add (M.S j))
      letI : Mul ((M.restrict F).S ⟨j, hF⟩) := inferInstanceAs (Mul (M.S j))
      (M.restrict F).DefinesRing ⟨j, hF⟩ ∧ (M.restrict F).HasCofinalFamily ⟨j, hF⟩ := by
  obtain ⟨𝓕, h𝓕, hfin, hcof⟩ := h
  obtain ⟨F₁, hF₁, h₁⟩ := hj.definable_add.exists_restrict
  obtain ⟨F₂, hF₂, h₂⟩ := hj.definable_mul.exists_restrict
  obtain ⟨F₃, hF₃, h₃⟩ := h𝓕.exists_restrict
  let F : Set I := {j} ∪ F₁ ∪ F₂ ∪ F₃
  have hF : j ∈ F := .inl (.inl (.inl rfl))
  refine ⟨F, (((finite_singleton j).union hF₁).union hF₂).union hF₃, hF, ?_⟩
  let _ : Add ((M.restrict F).S ⟨j, hF⟩) := inferInstanceAs (Add (M.S j))
  let _ : Mul ((M.restrict F).S ⟨j, hF⟩) := inferInstanceAs (Mul (M.S j))
  exact ⟨⟨h₁ F (fun x hx => .inl (.inl (.inr hx))) fun _ => hF,
    h₂ F (fun x hx => .inl (.inr hx)) fun _ => hF⟩, 𝓕, h₃ F (fun x hx => .inr hx) hF, hfin, hcof⟩

end Restrict

/-! ### The theorems for a field that is one of the sorts -/

section Main

variable [Field (M.S j)]

/-- **Cofinal families of finite sets, and arithmetic, for structures with several sorts.** Let `M`
be a structure with any number of sorts. Let the sort `j` be a field `K` that is not locally finite,
and let the field operations of `K` be definable in `M`. Suppose that some uniformly definable
family of finite subsets of `K` is cofinal: every finite subset of `K` is contained in a member of
the family. The parameters of the family are tuples of elements of arbitrary sorts. Then

1. the family of all finite subsets of `K` is uniformly definable in `M`;
2. if `K` has characteristic zero, then the set of natural numbers is a definable subset of `K`, and
   if `θ` is an element of `K` that is transcendental over the prime field `⊥`, then the set of all
   powers `θ ^ n` is a definable subset of `K`;
3. a structure that is isomorphic to `(ℕ, +, ·)` is definable in `M`, and its universe is a
   definable subset of `K`.

Definable means definable in the structure `M` with several sorts, with parameters. -/
theorem DefinesRing.arithmetic_of_hasCofinalFamily (hj : M.DefinesRing j)
    (hK : ¬IsLocallyFinite (M.S j)) (h : M.HasCofinalFamily j) :
    M.IsUniformlyDefinable j {S | S.Finite} ∧
      ((CharZero (M.S j) → M.Definable₁ j (range (Nat.cast : ℕ → M.S j))) ∧
        ∀ θ : M.S j, Transcendental (⊥ : Subfield (M.S j)) θ →
          M.Definable₁ j (range fun n : ℕ => θ ^ n)) ∧
      M.DefinesNat j := by
  obtain ⟨F, hF, hjF, hj', h'⟩ := hj.exists_restrict h
  have := hF.to_subtype
  let _ : Field ((M.restrict F).S ⟨j, hjF⟩) := inferInstanceAs (Field (M.S j))
  obtain ⟨h₁, ⟨h₂, h₃⟩, e, he, hr, hadd, hmul⟩ := DefinesRing.arithmetic_of_finite hj' hK h'
  exact ⟨h₁.of_restrict, ⟨fun h => (h₂ h).of_restrict, fun θ hθ => (h₃ θ hθ).of_restrict⟩, e, he,
    hr.of_restrict, hadd.of_restrict, hmul.of_restrict⟩

/-- **All finite sets are uniformly definable, for structures with several sorts.** Let `M` be a
structure with any number of sorts. Let the sort `j` be an infinite field `K`, and let the field
operations of `K` be definable in `M`. If some uniformly definable family of finite subsets of `K`
is cofinal, then the family of all finite subsets of `K` is uniformly definable in `M`. -/
theorem DefinesRing.isUniformlyDefinable_finite_of_infinite [Infinite (M.S j)]
    (hj : M.DefinesRing j) (h : M.HasCofinalFamily j) :
    M.IsUniformlyDefinable j {S | S.Finite} := by
  obtain ⟨F, hF, hjF, hj', h'⟩ := hj.exists_restrict h
  have := hF.to_subtype
  let _ : Field ((M.restrict F).S ⟨j, hjF⟩) := inferInstanceAs (Field (M.S j))
  have : Infinite ((M.restrict F).S ⟨j, hjF⟩) := inferInstanceAs (Infinite (M.S j))
  exact (isUniformlyDefinable_finite_of_total
    (hj'.isDefinableRing.isUniformlyDefinable_finite_of_infinite h'.hasCofinalFamilyOn)).of_restrict

end Main

end P0095.ManySorted
