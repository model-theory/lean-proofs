module

public import Formalized.Common.Forking
public import Formalized.Vendor.PaperLib.ModelTheory.Stability

/-!
# Stable theories are NSOP₁

The definitions are in `Formalized.Common.Forking`. Let the tuples `bₛ`, for all finite sequences
`s` of zeros and ones, show that the formula `φ(x; y)` has the property SOP₁, and let `aₙ` satisfy
`φ(x; bₜ)` for all initial segments `t` of the sequence `0ⁿ1`. Then `φ(aₙ; b_{0ᵐ})` is true if and
only if `m ≤ n`: for `m > n` the sequence `0ᵐ` extends `0ⁿ0`, so that the formulas `φ(x; b_{0ᵐ})`
and `φ(x; b_{0ⁿ1})` have no common solution. So `φ` has the order property.

* `FirstOrder.Language.Formula.HasSOPOneIn.hasOrderPropertyAt`,
  `FirstOrder.Language.Theory.HasSOPOne.hasOrderProperty`: a formula with SOP₁ has the order
  property.
* `FirstOrder.Language.Theory.IsStable.isNSOP1`: a stable theory is NSOP₁.
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- A formula with the property SOP₁ in a structure has the order property of every finite length
there. -/
theorem Formula.HasSOPOneIn.hasOrderPropertyAt {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : φ.HasSOPOneIn M) (k : ℕ) : φ.HasOrderPropertyAt M k := by
  obtain ⟨b, hpath, hsplit⟩ := h
  choose a ha using fun n : ℕ => hpath (List.replicate n false ++ [true])
  have key (n m : ℕ) : φ.Realize (Sum.elim (a n) (b (List.replicate m false))) ↔ m ≤ n := by
    refine ⟨fun h => ?_, fun h => ha n _ ?_⟩
    · by_contra! hnm
      refine hsplit (List.replicate n false) _ ?_ ⟨a n, h, ha n _ List.prefix_rfl⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hnm
      refine ⟨List.replicate r false, ?_⟩
      rw [← List.replicate_succ', List.replicate_append_replicate, Nat.add_right_comm]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨List.replicate r false ++ [true], by
        rw [← List.append_assoc, List.replicate_append_replicate]⟩
  refine ⟨fun i => a (k - 1 - i), fun j => b (List.replicate (k - j) false), fun i j => ?_⟩
  rw [key, Fin.lt_def]
  omega

namespace Theory

variable {T : L.Theory} {φ : L.Formula (α ⊕ β)}

/-- A formula with the property SOP₁ in a model of `T` has the order property over `T`. -/
theorem HasSOPOne.hasOrderProperty (h : T.HasSOPOne φ) : T.HasOrderProperty φ :=
  let ⟨M, h₁, h₂, h₃, h₄⟩ := h
  hasOrderProperty_iff_forall_nat.2 fun k => ⟨M, h₁, h₂, h₃, h₄.hasOrderPropertyAt k⟩

/-- **A stable theory is NSOP₁.** -/
theorem IsStable.isNSOP1 (h : T.IsStable) : T.IsNSOP1 := fun m n φ hφ => h m n φ hφ.hasOrderProperty

end Theory

end FirstOrder.Language
