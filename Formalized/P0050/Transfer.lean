module

public import Formalized.P0050.Defs

/-!
# P0050: from one structure to its theory

The parts of the proof on graphs concern one structure `M`. Here the results are transferred to the
complete theory of `M`.

* `P0050.isDpMinimal_completeTheory`: if in the structure `M` the size of the patterns of any two
  formulas in a single variable is bounded, then the complete theory of `M` is dp-minimal. The
  reason is that one sentence, `P0050.gridSentence`, says that there is a pattern of a given size.
  The language is arbitrary.
* `P0050.not_hasVCDensityLE_edge`: if in a graph `M` the number of the traces of neighbourhoods on
  finite sets is not bounded linearly, then in the complete theory of `M` the formula `E(x; y)` does
  not have VC-density at most one.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Structure

namespace P0050

/-! ### Patterns of a given size are expressed by a sentence -/

section Grid

variable {L : Language.{u, v}} {m₀ m₁ : ℕ}

open Classical in
/-- The formula `χ` if `P` is true, and the negation of `χ` otherwise. -/
noncomputable def lit {α : Type*} (P : Prop) (χ : L.Formula α) : L.Formula α :=
  if P then χ else χ.not

theorem realize_lit {α : Type*} {P : Prop} {χ : L.Formula α} {M : Type w} [L.Structure M]
    {v : α → M} : (lit P χ).Realize v ↔ (χ.Realize v ↔ P) := by
  by_cases h : P <;> simp [lit, h]

/-- The variables of the sentence `gridSentence φ ψ N`: the components of the tuples `bₖ` and `cₗ`,
and the elements `aᵢⱼ`. -/
abbrev GridVar (N m₀ m₁ : ℕ) : Type := (Fin N × Fin m₀) ⊕ (Fin N × Fin m₁) ⊕ (Fin N × Fin N)

/-- The sentence that says that there is a pattern of the formulas `φ(x; y)` and `ψ(x; z)` with `N`
rows and `N` columns. -/
noncomputable def gridSentence (φ : L.Formula (Fin 1 ⊕ Fin m₀)) (ψ : L.Formula (Fin 1 ⊕ Fin m₁))
    (N : ℕ) : L.Sentence :=
  Formula.iExs (GridVar N m₀ m₁) <| Formula.iInf fun p : Fin N × Fin N =>
    (Formula.iInf fun k : Fin N => lit (k = p.1)
      (φ.relabel (Sum.elim (fun _ => .inr (.inr (.inr p))) fun u => .inr (.inl (k, u))))) ⊓
    (Formula.iInf fun l : Fin N => lit (l = p.2)
      (ψ.relabel (Sum.elim (fun _ => .inr (.inr (.inr p))) fun u => .inr (.inr (.inl (l, u))))))

theorem realize_gridSentence {M : Type w} [L.Structure M] {φ : L.Formula (Fin 1 ⊕ Fin m₀)}
    {ψ : L.Formula (Fin 1 ⊕ Fin m₁)} {N : ℕ} : M ⊨ gridSentence φ ψ N ↔ HasGrid M φ ψ N := by
  have key : ∀ (m : ℕ) (e : Empty ⊕ GridVar N m₀ m₁ → M) (p : Fin N × Fin N)
      (g : Fin m → Empty ⊕ GridVar N m₀ m₁),
      e ∘ Sum.elim (fun _ : Fin 1 => .inr (.inr (.inr p))) g =
        Sum.elim ![e (.inr (.inr (.inr p)))] (e ∘ g) := fun m e p g => by
    funext i
    rcases i with i | i
    · rw [Subsingleton.elim i 0]; rfl
    · rfl
  simp only [Sentence.Realize, gridSentence, Formula.realize_iExs, Formula.realize_iInf,
    Formula.realize_inf, realize_lit, Formula.realize_relabel, key]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨fun k u => e (.inl (k, u)), fun l u => e (.inr (.inl (l, u))),
      fun i j => e (.inr (.inr (i, j))), fun i j => he (i, j)⟩
  · rintro ⟨b, c, a, h⟩
    exact ⟨Sum.elim (fun p => b p.1 p.2) (Sum.elim (fun p => c p.1 p.2) fun p => a p.1 p.2),
      fun p => h p.1 p.2⟩

/-- Let `M` be a structure such that for any two formulas `φ(x; y)` and `ψ(x; z)`, where `x` is a
single variable, the size of the patterns of `φ` and `ψ` in `M` is bounded. Then the complete theory
of `M` is dp-minimal. -/
theorem isDpMinimal_completeTheory {M : Type w} [L.Structure M] [Nonempty M]
    (h : ∀ (m₀ m₁ : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m₀)) (ψ : L.Formula (Fin 1 ⊕ Fin m₁)),
      ∃ N, ¬ HasGrid M φ ψ N) : (L.completeTheory M).IsDpMinimal := by
  intro M' _ _ _ m n φ ψ b c H
  obtain ⟨N, hN⟩ := h m n φ ψ
  choose a hb hc using H
  have hM' : HasGrid M' φ ψ N := ⟨fun i => b i, fun j => c j, fun i j => a i j, fun i j =>
    ⟨fun k => (hb i j k).trans Fin.ext_iff.symm, fun l => (hc i j l).trans Fin.ext_iff.symm⟩⟩
  exact hN (realize_gridSentence.1
    ((realize_iff_of_model_completeTheory M M' _).1 (realize_gridSentence.2 hM')))

end Grid

/-! ### The number of types of the edge relation -/

/-- If the structure `M` is the graph `G`, and if the number of the sets `N(x) ∩ B` is not bounded
linearly, then in the complete theory of `M` the formula `E(x; y)` does not have VC-density at most
one. -/
theorem not_hasVCDensityLE_edge {M : Type} [Language.graph.Structure M] [Nonempty M]
    {G : SimpleGraph M} (hG : ∀ xs : Fin 2 → M, RelMap adj xs ↔ G.Adj (xs 0) (xs 1))
    (h : HasNoLinearBound G) : ¬ (Language.graph.completeTheory M).HasVCDensityLE edge 1 := by
  classical
  rintro ⟨K, hK⟩
  obtain ⟨B, hB, hlt⟩ := h K
  let e : M → Fin 1 → M := fun b => ![b]
  have he : Function.Injective e := fun b b' h => congrFun h 0
  have key : ∀ x : M, {b : M | b ∈ B ∧ G.Adj x b} = e ⁻¹' edge.typeOver (M := M) (B.image e) ![x] :=
    fun x => by
      ext b
      simp [edge, hG, he.eq_iff, e, Formula.realize_rel₂]
  have hfin := edge.finite_range_typeOver (M := M) (B.image e).finite_toSet
  refine hlt.not_ge ?_
  calc (Set.range fun x : M => {b : M | b ∈ B ∧ G.Adj x b}).ncard
      ≤ ((e ⁻¹' ·) '' Set.range (edge.typeOver (M := M) (B.image e))).ncard := by
        refine Set.ncard_le_ncard ?_ (hfin.image _)
        rintro _ ⟨x, rfl⟩
        exact ⟨_, ⟨![x], rfl⟩, (key x).symm⟩
    _ ≤ (Set.range (edge.typeOver (M := M) (B.image e))).ncard := Set.ncard_image_le hfin
    _ ≤ K * (B.image e).card ^ 1 := hK M _ (hB.image e)
    _ ≤ K * B.card := by rw [pow_one]; exact Nat.mul_le_mul_left K Finset.card_image_le

end P0050
