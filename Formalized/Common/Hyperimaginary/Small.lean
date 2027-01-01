module

public import Formalized.Common.Hyperimaginary
public import Mathlib.ModelTheory.Encoding
import Mathlib.Logic.Small.List

/-!
# The bounded closure is interdefinable with a small set

Let `𝕄` be a monster model in `Type (l + 1)`; small sets are those that are in bijection with a type
in `Type l` (see `Formalized.Common.Hyperimaginary`). We assume that the language is small, too. The
bounded closure `bdd A` of a small set `A` of hyperimaginaries is not small, because there are
hyperimaginaries of tuples of any length. But all its subsets are interdefinable with small sets.
Therefore one can speak about types over `bdd A` or over `bdd A ∩ bdd B` as if these sets were
small.

* `FirstOrder.Language.Hyperimaginary.exists_sequences`: every hyperimaginary is interdefinable with
  a set of hyperimaginaries of sequences, that is, of tuples indexed by the natural numbers.
* `FirstOrder.Language.HyperSort.small_setOf_index_eq`: there is only a small number of sorts of
  hyperimaginaries with a given index type.
* `FirstOrder.Language.small_setOf_mem_bdd`: in every sort only a small number of hyperimaginaries
  is bounded over a small set `A`.
* `FirstOrder.Language.exists_small_fixesAll_iff`: every subset of `bdd A` is interdefinable with a
  small subset of `bdd A`.

For the bounded closure itself see E. Casanovas, *Stable and simple theories (Lecture notes)*, 2007,
Proposition 15.14.
-/

@[expose] public section

universe u v w l u₁

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {𝕄 : Type (l + 1)} [L.Structure 𝕄]

/-! ### Formulas and definable sets -/

/-- If the language and the set of variables are small, then there is only a small number of
formulas. -/
theorem small_formula [Small.{l} L.Symbols] (α : Type u₁) [Small.{l} α] :
    Small.{l} (L.Formula α) := by
  have hF : Small.{l} (Σ n, L.Functions n) := small_of_injective (β := L.Symbols) Sum.inl_injective
  have hR : Small.{l} (Σ n, L.Relations n) := small_of_injective (β := L.Symbols) Sum.inr_injective
  have hT (n : ℕ) : Small.{l} (L.Term (α ⊕ Fin n)) :=
    small_of_injective Term.encoding.encode_injective
  have : Small.{l} (Σ n, L.BoundedFormula α n) :=
    small_of_injective BoundedFormula.encoding.encode_injective
  exact small_of_injective (f := Sigma.mk (β := L.BoundedFormula α) 0) sigma_mk_injective

/-- If the language is small, then only a small number of sets is definable over a small set. -/
theorem small_setOf_definable [Small.{l} L.Symbols] (A : Set M) [Small.{l} A] (J : Type u₁)
    [Small.{l} J] : Small.{l} {Y : Set (J → M) | A.Definable L Y} := by
  have := small_formula.{u, v, l} (L := L) (A ⊕ J)
  refine small_subset
    (s := Set.range fun φ : L.Formula (A ⊕ J) => {x : J → M | φ.Realize (Sum.elim (↑) x)}) ?_
  rintro Y hY
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.1 hY
  exact ⟨φ, rfl⟩

/-- Whether a tuple lies in a definable set depends only on finitely many of its members. -/
theorem _root_.Set.Definable.exists_finset_congr {A : Set M} {J : Type u₁} {Y : Set (J → M)}
    (hY : A.Definable L Y) :
    ∃ V : Finset J, ∀ x y : J → M, (∀ i ∈ V, x i = y i) → (x ∈ Y ↔ y ∈ Y) := by
  classical
  obtain ⟨φ, rfl⟩ := hY
  refine ⟨φ.freeVarFinset, fun x y hxy => ?_⟩
  have h (z : J → M) (hz : ∀ i : φ.freeVarFinset, x i = z i) :=
    BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
      (v := fun i : φ.freeVarFinset => x i) (xs := default) z hz
  exact (h x fun _ => rfl).symm.trans (h y fun i => hxy i i.2)

/-! ### Neighbourhoods of a type-definable equivalence relation -/

namespace HyperSort

/-- The set `Y` of pairs of tuples is a **neighbourhood** of the equivalence relation of the sort
`S`: it is definable without parameters and contains all pairs of equivalent tuples. -/
def IsNhd (S : HyperSort.{u, v, w, l} L M) (Y : Set (S.Index ⊕ S.Index → M)) : Prop :=
  (∅ : Set M).Definable L Y ∧ ∀ x y, S.rel x y → Sum.elim x y ∈ Y

/-- The equivalence relation is the intersection of its neighbourhoods. -/
theorem rel_iff_forall_isNhd (S : HyperSort.{u, v, w, l} L M) {x y : S.Index → M} :
    S.rel x y ↔ ∀ Y, S.IsNhd Y → Sum.elim x y ∈ Y := by
  refine ⟨fun h Y hY => hY.2 x y h, fun h => ?_⟩
  have := Set.typeDefinable_iff_forall_mem.1 S.typeDefinable (Sum.elim x y) fun Y hY hSY =>
    h Y ⟨hY, fun x' y' h' => hSY (by simpa using h')⟩
  simpa using this

/-- Compactness for the transitivity: every neighbourhood `Y` contains the pair `(x, z)` if `(x, y)`
and `(z, y)` lie in a certain smaller neighbourhood. -/
theorem IsNhd.exists_trans (h : L.IsSaturated univ.{l, l + 1} 𝕄)
    {S : HyperSort.{u, v, l + 1, l} L 𝕄} {Y : Set (S.Index ⊕ S.Index → 𝕄)} (hY : S.IsNhd Y) :
    ∃ Z, S.IsNhd Z ∧ ∀ x y z, Sum.elim x y ∈ Z → Sum.elim z y ∈ Z → Sum.elim x z ∈ Y := by
  classical
  by_contra! hno
  -- look for a triple of tuples such that no neighbourhood is large enough
  let p (i j : Fin 3) : S.Index ⊕ S.Index → Fin 3 × S.Index := Sum.elim (Prod.mk i) (Prod.mk j)
  have hp (v : Fin 3 × S.Index → 𝕄) (i j : Fin 3) :
      v ∘ p i j = Sum.elim (fun m => v (i, m)) fun m => v (j, m) := Sum.comp_elim ..
  let X : Option {Z // S.IsNhd Z} → Set (Fin 3 × S.Index → 𝕄) := fun o =>
    o.elim ((· ∘ p 0 2) ⁻¹' Y)ᶜ fun Z => (· ∘ p 0 1) ⁻¹' Z.1 ∩ (· ∘ p 2 1) ⁻¹' Z.1
  obtain ⟨v, hv⟩ : (⋂ i, X i).Nonempty := by
    refine h.iInter_nonempty aleph0_lt_univ.le (A := ∅) (mk_lt_univ _) (lift_mk_lt_lift_univ _) ?_
      fun s => ?_
    · rintro (_ | Z)
      · exact (hY.1.preimage_comp _).compl
      · exact (Z.2.1.preimage_comp _).inter (Z.2.1.preimage_comp _)
    · obtain ⟨x, y, z, hxy, hzy, hxz⟩ := hno (⋂ Z ∈ s.eraseNone, Z.1)
        ⟨Set.definable_biInter_finset (fun Z => Z.2.1) _, fun x y hxy =>
          Set.mem_iInter₂.2 fun Z _ => Z.2.2 x y hxy⟩
      have hxyz (i j : Fin 3) : (fun q : Fin 3 × S.Index => ![x, y, z] q.1 q.2) ∘ p i j =
        Sum.elim (![x, y, z] i) (![x, y, z] j) := hp _ i j
      refine ⟨fun q => ![x, y, z] q.1 q.2, Set.mem_iInter₂.2 ?_⟩
      rintro (_ | Z) hi
      · exact fun h => hxz (by rwa [Set.mem_preimage, hxyz] at h)
      · have hZ := Finset.mem_eraseNone.2 hi
        refine ⟨?_, ?_⟩
        · rw [Set.mem_preimage, hxyz]
          exact Set.mem_iInter₂.1 hxy Z hZ
        · rw [Set.mem_preimage, hxyz]
          exact Set.mem_iInter₂.1 hzy Z hZ
  rw [Set.mem_iInter] at hv
  have key (i j : Fin 3) (H : ∀ Z : {Z // S.IsNhd Z}, v ∘ p i j ∈ Z.1) :
      S.rel (fun m => v (i, m)) fun m => v (j, m) :=
    S.rel_iff_forall_isNhd.2 fun Z hZ => hp v i j ▸ H ⟨Z, hZ⟩
  refine hv none ?_
  rw [Set.mem_preimage, hp]
  exact hY.2 _ _ (S.rel.trans (key 0 1 fun Z => (hv (some Z)).1)
    (S.rel.symm (key 2 1 fun Z => (hv (some Z)).2)))

/-- If the language is small, then there is only a small number of sorts with a given index type. -/
theorem small_setOf_index_eq [Small.{l} L.Symbols] (I : Type l) :
    Small.{l} {S : HyperSort.{u, v, w, l} L M | S.Index = I} := by
  let R := {r : Setoid (I → M) // (∅ : Set M).TypeDefinable L
    {x : I ⊕ I → M | r (x ∘ Sum.inl) (x ∘ Sum.inr)}}
  have hR (r r' : R) (h : ∀ Y : Set (I ⊕ I → M), (∅ : Set M).Definable L Y →
      {x | r.1 (x ∘ Sum.inl) (x ∘ Sum.inr)} ⊆ Y → {x | r'.1 (x ∘ Sum.inl) (x ∘ Sum.inr)} ⊆ Y)
      (x y : I → M) (hxy : r'.1 x y) : r.1 x y := by
    have := Set.typeDefinable_iff_forall_mem.1 r.2 (Sum.elim x y) fun Y hY hr =>
      h Y hY hr (by simpa using hxy)
    simpa using this
  -- a sort is determined by the definable sets that contain its equivalence relation
  have := small_setOf_definable.{u, v, w, l} (L := L) (∅ : Set M) (I ⊕ I)
  have : Small.{l} R := by
    refine small_of_injective (f := fun r : R =>
      {Y : {Y : Set (I ⊕ I → M) | (∅ : Set M).Definable L Y} |
        {x | r.1 (x ∘ Sum.inl) (x ∘ Sum.inr)} ⊆ Y.1}) fun r r' h => ?_
    have h (Y) (hY : (∅ : Set M).Definable L Y) := Set.ext_iff.1 h ⟨Y, hY⟩
    exact Subtype.ext (Setoid.ext fun x y =>
      ⟨hR r' r (fun Y hY => (h Y hY).2) x y, hR r r' (fun Y hY => (h Y hY).1) x y⟩)
  refine small_of_surjective
    (f := fun r : R => (⟨⟨I, r.1, r.2⟩, rfl⟩ : {S : HyperSort L M | S.Index = I})) ?_
  rintro ⟨⟨_, r, hr⟩, rfl⟩
  exact ⟨⟨r, hr⟩, rfl⟩

end HyperSort

/-! ### Hyperimaginaries of sequences -/

/-- Let `Y` be a neighbourhood of the equivalence relation of `e`. There is a hyperimaginary `f` of
a sequence that is fixed by all automorphisms that fix `e`, and such that all automorphisms that fix
`f` move the representative of `e` only inside of `Y`. -/
theorem Hyperimaginary.exists_sequence_of_isNhd (h : L.IsMonster univ.{l, l + 1} 𝕄) [Nonempty 𝕄]
    (e : Hyperimaginary.{u, v, l + 1, l} L 𝕄) {Y : Set (e.sort.Index ⊕ e.sort.Index → 𝕄)}
    (hY : e.sort.IsNhd Y) :
    ∃ f : Hyperimaginary.{u, v, l + 1, l} L 𝕄, f.sort.Index = ULift.{l} ℕ ∧ ∀ σ : 𝕄 ≃[L] 𝕄,
      (e.map σ = e → f.map σ = f) ∧ (f.map σ = f → Sum.elim (σ ∘ e.rep) e.rep ∈ Y) := by
  classical
  -- a decreasing sequence of neighbourhoods whose intersection is an equivalence relation
  choose! Z hZ hZ' using fun Y (hY : e.sort.IsNhd Y) => hY.exists_trans h.isSaturated
  let N (n : ℕ) : Set (e.sort.Index ⊕ e.sort.Index → 𝕄) := Z^[n] Y
  have hsucc (n : ℕ) : N (n + 1) = Z (N n) := Function.iterate_succ_apply' Z n Y
  have hN (n : ℕ) : e.sort.IsNhd (N n) := by
    induction n with
    | zero => exact hY
    | succ n ih => exact hsucc n ▸ hZ _ ih
  have hN' (n : ℕ) (x y z) (hx : ∀ n, Sum.elim x y ∈ N n) (hz : ∀ n, Sum.elim z y ∈ N n) :
      Sum.elim x z ∈ N n :=
    hZ' _ (hN n) x y z (hsucc n ▸ hx (n + 1)) (hsucc n ▸ hz (n + 1))
  have hrefl (x) (n : ℕ) : Sum.elim x x ∈ N n := (hN n).2 _ _ (e.sort.rel.refl x)
  -- the countable set `W` of the variables on which these neighbourhoods depend
  choose V hV using fun n => (hN n).1.exists_finset_congr
  let W : Set e.sort.Index := ⋃ n, {m | .inl m ∈ V n} ∪ {m | .inr m ∈ V n}
  have hW : W.Countable := Set.countable_iUnion fun n =>
    ((V n).finite_toSet.preimage Sum.inl_injective.injOn).countable.union
      ((V n).finite_toSet.preimage Sum.inr_injective.injOn).countable
  obtain ⟨ρ, hρ⟩ := Set.countable_iff_exists_injOn.1 hW
  let i (m : e.sort.Index) : ULift.{l} ℕ := ⟨ρ m⟩
  let S : HyperSort.{u, v, l + 1, l} L 𝕄 :=
    { Index := ULift.{l} ℕ
      rel :=
        { r := fun x y => ∀ n, Sum.elim (x ∘ i) (y ∘ i) ∈ N n
          iseqv :=
            { refl := fun x => hrefl _
              symm := fun {x y} hxy n => hN' n _ _ _ (hrefl _) hxy
              trans := fun {x y z} hxy hyz n =>
                hN' n _ _ _ hxy fun n => hN' n _ _ _ (hrefl _) hyz } }
      typeDefinable := by
        convert Set.TypeDefinable.iInter fun n =>
          ((hN n).1.preimage_comp (Sum.map i i)).typeDefinable using 1
        ext x
        simp only [Set.mem_iInter, Set.mem_preimage]
        refine forall_congr' fun n => iff_of_eq (congrArg (· ∈ N n) (funext fun m => ?_))
        rcases m with m | m <;> rfl }
  obtain ⟨c⟩ := ‹Nonempty 𝕄›
  let x : ULift.{l} ℕ → 𝕄 := Function.extend (fun m : W => i m) (fun m => e.rep m) fun _ => c
  have hx (m) (hm : m ∈ W) : x (i m) = e.rep m :=
    Function.Injective.extend_apply (f := fun m : W => i m)
      (fun m m' h => Subtype.ext (hρ m.2 m'.2 (congrArg ULift.down h))) _ _ ⟨m, hm⟩
  have key (σ : 𝕄 ≃[L] 𝕄) : (of S x).map σ = of S x ↔
      ∀ n, Sum.elim (σ ∘ e.rep) e.rep ∈ N n := by
    rw [map_of, of_eq_of]
    refine forall_congr' fun n => hV n _ _ ?_
    rintro (m | m) hm
    · exact congrArg σ (hx m (Set.mem_iUnion.2 ⟨n, .inl hm⟩))
    · exact hx m (Set.mem_iUnion.2 ⟨n, .inr hm⟩)
  exact ⟨of S x, rfl, fun σ => ⟨fun hσ => (key σ).2 fun n => (hN n).2 _ _ (map_eq_self_iff.1 hσ),
    fun hσ => (key σ).1 hσ 0⟩⟩

/-- Every hyperimaginary is interdefinable with a set of hyperimaginaries of sequences: the same
automorphisms fix them. -/
theorem Hyperimaginary.exists_sequences (h : L.IsMonster univ.{l, l + 1} 𝕄) [Nonempty 𝕄]
    (e : Hyperimaginary.{u, v, l + 1, l} L 𝕄) :
    ∃ E : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄), (∀ f ∈ E, f.sort.Index = ULift.{l} ℕ) ∧
      ∀ σ : 𝕄 ≃[L] 𝕄, e.map σ = e ↔ FixesAll σ E := by
  choose f hf hf' using fun Y : {Y // e.sort.IsNhd Y} => e.exists_sequence_of_isNhd h Y.2
  refine ⟨Set.range f, Set.forall_mem_range.2 hf, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · exact Set.forall_mem_range.2 fun Y => (hf' Y σ).1 hσ
  · exact map_eq_self_iff.2 (e.sort.rel_iff_forall_isNhd.2 fun Y hY =>
      (hf' ⟨Y, hY⟩ σ).2 (hσ _ ⟨⟨Y, hY⟩, rfl⟩))

/-! ### The bounded closure -/

/-- If the language is small, then in every sort only a small number of hyperimaginaries is bounded
over the small set `A`. -/
theorem small_setOf_mem_bdd (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} L.Symbols]
    (A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) [Small.{l} A]
    (S : HyperSort.{u, v, l + 1, l} L 𝕄) : Small.{l} {e ∈ bdd A | e.sort = S} := by
  let W : Set 𝕄 := ⋃ e : A, Set.range e.1.rep
  let X : Set (S.Index → 𝕄) := {x | Hyperimaginary.of S x ∈ bdd A}
  -- the types over `W` of the representatives; choose one tuple for each of these types
  let t (x : X) : Set {Y : Set (S.Index → 𝕄) | W.Definable L Y} := {Y | x.1 ∈ Y.1}
  have := small_setOf_definable.{u, v, l + 1, l} (L := L) W S.Index
  have : Small.{l} (Set.range t) := small_subtype _ _
  choose r hr using fun p : Set.range t => p.2
  have hO (p : Set.range t) : Small.{l} {e | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧
      (Hyperimaginary.of S (r p).1).map σ = e} := (r p).2
  refine small_subset (s := ⋃ p : Set.range t, {e | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧
    (Hyperimaginary.of S (r p).1).map σ = e}) ?_
  rintro e ⟨he, rfl⟩
  let x : X := ⟨e.rep, by rwa [Set.mem_ofPred_eq, e.of_rep]⟩
  have hx : L.SameTypeOver W (r ⟨t x, x, rfl⟩).1 e.rep :=
    sameTypeOver_iff_forall_definable.2 fun Y hY => Set.ext_iff.1 (hr ⟨t x, x, rfl⟩) ⟨Y, hY⟩
  obtain ⟨σ, hσ, hσx⟩ := (h.sameTypeOver_iff aleph0_lt_univ.le (mk_lt_univ W)
    (lift_mk_lt_lift_univ _)).1 hx
  refine Set.mem_iUnion.2 ⟨⟨t x, x, rfl⟩, σ, fun a ha => ?_, ?_⟩
  · exact (Hyperimaginary.map_congr (τ := Equiv.refl L 𝕄) fun i =>
      hσ _ (Set.mem_iUnion.2 ⟨⟨a, ha⟩, i, rfl⟩)).trans a.map_refl
  · rw [Hyperimaginary.map_of, show σ ∘ (r ⟨t x, x, rfl⟩).1 = e.rep from funext hσx, e.of_rep]

/-- **Subsets of a bounded closure are interdefinable with small sets.** Let the language be small,
let `A` be a small set of hyperimaginaries, and let `X ⊆ bdd A`, for example `X = bdd A ∩ bdd B`.
Then there is a small set `X₀ ⊆ bdd A` such that an automorphism fixes all members of `X` if and
only if it fixes all members of `X₀`. -/
theorem exists_small_fixesAll_iff (h : L.IsMonster univ.{l, l + 1} 𝕄) [Nonempty 𝕄]
    [Small.{l} L.Symbols] {A X : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)} [Small.{l} A]
    (hX : X ⊆ bdd A) :
    ∃ X₀ ⊆ bdd A, Small.{l} X₀ ∧ ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ X ↔ FixesAll σ X₀ := by
  choose E hE hE' using fun e : Hyperimaginary.{u, v, l + 1, l} L 𝕄 => e.exists_sequences h
  have hbdd : ⋃ e ∈ X, E e ⊆ bdd A := by
    refine Set.iUnion₂_subset fun e he f hf => ?_
    -- the conjugates of `f` are determined by those of `e`
    have : Small.{l} {e' | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧ e.map σ = e'} := hX he
    choose τ hτ using fun e' : {e' | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧ e.map σ = e'} => e'.2
    refine small_subset (s := Set.range fun e' => f.map (τ e')) ?_
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨⟨e.map σ, σ, hσ, rfl⟩, ?_⟩
    have := (hE' e (σ.symm.comp (τ ⟨e.map σ, σ, hσ, rfl⟩))).1 (by
      rw [← Hyperimaginary.map_map, (hτ _).2, Hyperimaginary.map_symm_map]) f hf
    rwa [← Hyperimaginary.map_map, Hyperimaginary.map_symm_eq_iff] at this
  refine ⟨⋃ e ∈ X, E e, hbdd, ?_, fun σ => ?_⟩
  · have := HyperSort.small_setOf_index_eq.{u, v, l + 1, l} (L := L) (M := 𝕄) (ULift.{l} ℕ)
    have := small_setOf_mem_bdd h A
    refine small_subset (s := ⋃ S : {S : HyperSort.{u, v, l + 1, l} L 𝕄 | S.Index = ULift.{l} ℕ},
      {e ∈ bdd A | e.sort = S}) fun f hf => ?_
    obtain ⟨e, -, hfe⟩ := Set.mem_iUnion₂.1 hf
    exact Set.mem_iUnion.2 ⟨⟨f.sort, hE e f hfe⟩, hbdd hf, rfl⟩
  · simp only [FixesAll, Set.mem_iUnion₂, exists_prop, forall_exists_index, and_imp]
    exact ⟨fun hσ f e he hf => (hE' e σ).1 (hσ e he) f hf,
      fun hσ e he => (hE' e σ).2 fun f hf => hσ f e he hf⟩

end FirstOrder.Language
