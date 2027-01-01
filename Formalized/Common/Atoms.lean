module

public import Formalized.Common.ElementarilyEquivalentTuples
public import Formalized.Common.VCMinimal
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Conditions that depend on finitely many other conditions

If one knows, for example from quantifier elimination, that the truth of a formula `φ(x; b)` depends
only on the truth of finitely many simple conditions on `x`, then one can read off properties of the
set `φ(M; b)`. Here are some general lemmas for this purpose. A point of view that they have in
common is that finitely many sets `E j` divide a set `X` into *atoms*: two points lie in the same
atom if they lie in the same sets `E j`.

* `BooleanSubalgebra.mem_closure_range_of_forall`: a union of atoms of finitely many sets is a
  Boolean combination of these sets.
* `Set.exists_finset_ordConnected_of_forall`: a union of atoms of `m` convex subsets of a linear
  order is a union of at most `4 ^ m` convex sets.
* `Set.Definable₁.exists_eq_unarySet`: a subset of a structure that is definable with parameters is
  an instance `φ(M; b)` of a formula `φ(x; y)` without parameters, where `y` is a finite tuple.
-/

@[expose] public section

/-- If membership in the set `D` depends only on membership in the finitely many sets `E j`, then
`D` is a Boolean combination of these sets. -/
theorem BooleanSubalgebra.mem_closure_range_of_forall {X κ : Type*} [Finite κ] {E : κ → Set X}
    {D : Set X} (h : ∀ x y, (∀ j, x ∈ E j ↔ y ∈ E j) → (x ∈ D ↔ y ∈ D)) :
    D ∈ closure (Set.range E) := by
  classical
  have hD : D = ⨆ s : {s : Set κ // ∃ x ∈ D, ∀ j, x ∈ E j ↔ j ∈ s},
      ⨅ j, if j ∈ (s : Set κ) then E j else (E j)ᶜ := by
    ext x
    simp only [Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · exact fun hx => ⟨⟨{j | x ∈ E j}, x, hx, fun j => Iff.rfl⟩, fun j => by
        split_ifs with hj
        exacts [hj, hj]⟩
    · rintro ⟨⟨s, y, hy, hys⟩, hx⟩
      refine (h x y fun j => (Iff.trans ?_ (hys j).symm)).2 hy
      specialize hx j
      split_ifs at hx with hj
      exacts [iff_of_true hx hj, iff_of_false hx hj]
  rw [hD]
  refine iSup_mem fun s => iInf_mem fun j => ?_
  split_ifs
  exacts [subset_closure ⟨j, rfl⟩, compl_mem (subset_closure ⟨j, rfl⟩)]

/-- If membership in the set `D` depends only on membership in the `m` convex sets `C j`, then `D`
is a union of at most `4 ^ m` convex sets. For the proof, one divides the linear order into convex
sets according to the answers to the following questions. For which `j` does `x` have a lower bound
in `C j`? For which `j` does it have an upper bound in `C j`? -/
theorem Set.exists_finset_ordConnected_of_forall {X κ : Type*} [LinearOrder X] [Finite κ]
    {C : κ → Set X} (hC : ∀ j, (C j).OrdConnected) {D : Set X}
    (h : ∀ x y, (∀ j, x ∈ C j ↔ y ∈ C j) → (x ∈ D ↔ y ∈ D)) :
    ∃ 𝒞 : Finset (Set X), 𝒞.card ≤ 4 ^ Nat.card κ ∧ (∀ A ∈ 𝒞, A.OrdConnected) ∧
      D = ⋃ A ∈ 𝒞, A := by
  classical
  have := Fintype.ofFinite κ
  let q (x : X) (j : κ) : Prop × Prop := (∃ y ∈ C j, y ≤ x, ∃ y ∈ C j, x ≤ y)
  have hq {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z) (h : q x = q z) : q y = q z := by
    funext j
    have hj := congrFun h j
    simp only [q, Prod.mk.injEq, eq_iff_iff] at hj ⊢
    refine ⟨⟨fun ⟨w, hw, h'⟩ => ⟨w, hw, h'.trans hyz⟩, fun h' => ?_⟩,
      ⟨fun ⟨w, hw, h'⟩ => hj.2.1 ⟨w, hw, hxy.trans h'⟩, fun ⟨w, hw, h'⟩ => ⟨w, hw, hyz.trans h'⟩⟩⟩
    obtain ⟨w, hw, h'⟩ := hj.1.2 h'
    exact ⟨w, hw, h'.trans hxy⟩
  have hmem (x : X) (j : κ) : x ∈ C j ↔ (q x j).1 ∧ (q x j).2 :=
    ⟨fun h => ⟨⟨x, h, le_rfl⟩, ⟨x, h, le_rfl⟩⟩,
      fun ⟨⟨y, hy, h⟩, ⟨z, hz, h'⟩⟩ => (hC j).out hy hz ⟨h, h'⟩⟩
  refine ⟨Finset.univ.image fun s => {x | x ∈ D ∧ q x = s}, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [Nat.card_eq_fintype_card])
  · intro A hA
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hA
    refine ⟨fun x hx z hz y hy => ?_⟩
    have hyz : q y = q z := hq hy.1 hy.2 (hx.2.trans hz.2.symm)
    exact ⟨(h z y fun j => by rw [hmem, hmem, hyz]).1 hz.1, hyz.trans hz.2⟩
  · ext x
    simp

namespace FirstOrder.Language

variable {L : Language}

/-- A subset of a structure that is definable with parameters is an instance `φ(M; b)` of a formula
`φ(x; y)` without parameters, where `y` is a finite tuple of variables. -/
theorem _root_.Set.Definable₁.exists_eq_unarySet {M : Type*} [L.Structure M] {A D : Set M}
    (h : A.Definable₁ L D) :
    ∃ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)) (b : Fin n → M), D = φ.unarySet b := by
  obtain ⟨A₀, -, h⟩ := Set.definable_iff_finitely_definable.1 h
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 h
  let e : (A₀ : Set M) ≃ Fin _ := Finite.equivFin _
  refine ⟨_, φ.relabel (Sum.elim (Sum.inr ∘ e) Sum.inl), fun k => e.symm k, ?_⟩
  ext x
  have hx : x ∈ D ↔ (fun _ => x) ∈ {v : Fin 1 → M | v 0 ∈ D} := Iff.rfl
  rw [hx, hφ, Formula.mem_unarySet, Formula.realize_relabel]
  refine iff_of_eq (congrArg φ.Realize (funext (Sum.rec (fun a => ?_) fun a => ?_)))
  · simp
  · simp

end FirstOrder.Language
