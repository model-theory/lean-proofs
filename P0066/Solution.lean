module

public import Formalized.P0066.Poly.Source

/-!
# Torsion-free abelian groups definable in o-minimal structures need not split

The proofs of the theorems in `P0066/Challenge.lean`. The definitions are those of
`Formalized/P0066/Source.lean` and `Formalized/Common/RealFieldWith.lean`. The first two theorems
are proved in `Formalized/P0066/Poly`, and the third one in the other files of `Formalized/P0066`.
-/

@[expose] public section

open FirstOrder P0066.Source

theorem P0066.not_forall_torsionFree_split :
    ¬ ∀ (M : Type) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [IsRealClosed M]
        [TopologicalSpace M] [OrderTopology M] (L : Language.{0, 0}) [L.Structure M],
        ExpandsField L M → IsOMinimal L M →
        ∀ (n : ℕ) (G : Set (Fin n → M)) [CommGroup G], IsDefinableGroup L G → HasDim L G 2 →
          (∀ g : G, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1) →
          ∃ H A : Subgroup G, IsDefinableSubgroup L H 1 ∧ IsDefinableSubgroup L A 1 ∧
            ∀ g : G, ∃ h ∈ H, ∃ a ∈ A, h * a = g :=
  P0066.Poly.not_forall_split

theorem P0066.exists_polynomiallyBounded_group :
    let G : Set (Fin 2 → ℝ) := {v | 0 < v 0}
    ∃ F : ℝ → ℝ → ℝ, letI := Language.realFieldWith fun v : Fin 2 → ℝ => F (v 0) (v 1);
      IsOMinimal (Language.realFieldLang 2) ℝ ∧
      (Language.realFieldLang 2).IsPolynomiallyBounded ∧
      ∃ _ : CommGroup G,
        (∀ g h : G, (g * h).1 = ![g.1 0 * h.1 0, g.1 1 + h.1 1 + F (g.1 0) (h.1 0)]) ∧
        IsDefinableGroup (Language.realFieldLang 2) G ∧ HasDim (Language.realFieldLang 2) G 2 ∧
        (∀ g : G, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1) ∧
        ∀ H : Subgroup G,
          IsDefinableSubgroup (Language.realFieldLang 2) H 1 ↔ ∀ g, g ∈ H ↔ g.1 0 = 1 :=
  P0066.Poly.exists_group

theorem P0066.exists_cocycle_not_coboundary :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℝ) (F : ℝ → ℝ → ℝ),
      ExpandsField L ℝ ∧ IsOMinimal L ℝ ∧ Continuous (Function.uncurry F) ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | F (v 0) (v 1) = v 2} ∧
      (∀ x y, F x y = F y x) ∧ (∀ x y z, F x y + F (x + y) z = F x (y + z) + F y z) ∧
      ¬ ∃ b : ℝ → ℝ, (Set.univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 1 = b (v 0)} ∧
        ∀ x y, F x y = b (x + y) - b x - b y := by
  obtain ⟨a, -, hF, homin, -, h⟩ := P0066.exists_counterexample
  let := P0066.str a
  refine ⟨P0066.Lc, P0066.str a, P0066.F a,
    ⟨(P0066.Dfn.le (.var 1) (.var 0)).not.congr fun _ ↦ not_le, P0066.dfn_rel .add,
      P0066.dfn_rel .mul⟩, isOMinimal_iff.2 homin, hF, P0066.dfn_rel .cocycle, P0066.F_comm a,
    fun x y z ↦ (P0066.F_cocycle a x y z).trans (add_comm _ _), ?_⟩
  rintro ⟨b, hb, hab⟩
  exact h b hb hab
