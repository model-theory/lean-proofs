module

public import Formalized.P0049.Tree
import Formalized.P0049.Cardinals
import Formalized.P0049.Dichotomy

/-!
# Lower bounds for theories that are not simple

Let `T` be a complete theory with infinite models that is not simple, and let `κ ≤ λ` be infinite
cardinals.

* `FirstOrder.Language.Theory.power_le_typeCount_of_not_isSimple`: if `2 ^ κ < λ ^ κ`, then
  `λ ^ κ ≤ f_T(κ, λ)`.
* `FirstOrder.Language.Theory.lt_typeCount_of_not_isSimple`: `κ < f_T(κ, κ)`.

If `T` has the tree property of the second kind, then `λ ^ κ ≤ f_T(κ, λ)` in any case. Otherwise
some formula has the tree property with pairwise inconsistent children, and by compactness every
tree with at most `κ` levels and at most `λ` nodes gives as many pairwise inconsistent partial types
as it has branches.
-/

public section

universe u v

open Cardinal Set

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory} {kap lam : Cardinal.{max u v}}

section

variable (hT : T.IsComplete)
  (hinf : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], Infinite M)

include hT hinf

/-- If some formula has the tree property with pairwise inconsistent children, then the number of
branches of a tree with at most `κ` levels and at most `λ` nodes is a lower bound for
`f_T(κ, λ)`. -/
theorem mk_le_typeCount_of_hasTwoTreePropertyIn {n l : ℕ} {φ : L.Formula (Fin n ⊕ Fin l)}
    {N : Type (max u v)} [L.Structure N] [Nonempty N] [N ⊨ T] (h : φ.HasTwoTreePropertyIn N)
    (hlam : ℵ₀ ≤ lam) {Θ Λ : Type (max u v)} [LinearOrder Θ] [WellFoundedLT Θ] (𝓑 : Set (Θ → Λ))
    (hΘ : #Θ ≤ kap) (hV : #{v : TreeNode Θ Λ | ∃ η ∈ 𝓑, ∃ j, nodeAt η j = v} ≤ lam) :
    #𝓑 ≤ T.typeCount kap lam := by
  obtain ⟨𝕄, _, _, _, -, κ, _, _, hκ, h𝕄⟩ :=
    exists_bigMonster_extension hinf N (max lam #(TreeNode Θ Λ))
  have : SmallerThan κ (TreeNode Θ Λ) := .of_mk_lt ((le_max_right _ _).trans_lt hκ)
  obtain ⟨d, hd⟩ := exists_isFormulaTree (Λ := Λ) hT (𝕄 := 𝕄) (κ := κ) (φ := fun _ : Θ => φ)
    (k := fun _ => 2) (fun _ => two_ne_zero) fun E =>
      ⟨N, inferInstance, inferInstance, inferInstance, h.exists_isFormulaTree E⟩
  exact le_typeCount_of_isFormulaTree hlam ((le_max_left _ _).trans h𝕄) hΘ hd 𝓑 hV

/-- If `T` is not simple and `2 ^ κ < λ ^ κ`, then `λ ^ κ ≤ f_T(κ, λ)`. -/
theorem power_le_typeCount_of_not_isSimple (h : ¬ T.IsSimple) (hkap : ℵ₀ ≤ kap) (hle : kap ≤ lam)
    (hlt : 2 ^ kap < lam ^ kap) : lam ^ kap ≤ T.typeCount kap lam := by
  rcases exists_hasTwoTreePropertyIn_or_hasTreePropertyTwo h with
    ⟨n, l, φ, N, _, _, _, hφ⟩ | ⟨n, l, φ, hφ⟩
  · obtain ⟨Θ, Λ, _, _, 𝓑, hΘ, hV, h𝓑⟩ := P0049.exists_tree_of_two_power_lt hkap hle hlt
    exact h𝓑.trans (mk_le_typeCount_of_hasTwoTreePropertyIn hT hinf hφ (hkap.trans hle) 𝓑 hΘ hV)
  · exact hφ.power_le_typeCount hT hinf hkap hle

/-- If `T` is not simple, then `κ < f_T(κ, κ)`. -/
theorem lt_typeCount_of_not_isSimple (h : ¬ T.IsSimple) (hkap : ℵ₀ ≤ kap) :
    kap < T.typeCount kap kap := by
  rcases exists_hasTwoTreePropertyIn_or_hasTreePropertyTwo h with
    ⟨n, l, φ, N, _, _, _, hφ⟩ | ⟨n, l, φ, hφ⟩
  · obtain ⟨Θ, Λ, _, _, 𝓑, hΘ, hV, h𝓑⟩ := P0049.exists_tree_of_aleph0_le hkap
    exact h𝓑.trans_le (mk_le_typeCount_of_hasTwoTreePropertyIn hT hinf hφ hkap 𝓑 hΘ hV)
  · refine ((cantor kap).trans_eq (power_self_eq hkap).symm).trans_le ?_
    exact hφ.power_le_typeCount hT hinf hkap le_rfl

end

end FirstOrder.Language.Theory
