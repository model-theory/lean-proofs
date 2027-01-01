module

public import Formalized.Common.Forking

/-!
# Simple theories are NSOP₁

The definitions are in `Formalized.Common.Forking`. If tuples `bₛ`, for all finite sequences `s` of
zeros and ones, show that a formula has the property SOP₁, then a subfamily shows that it has the
tree property: the sequence `i₁, …, iₙ` of natural numbers gets the tuple that belongs to the
sequence `0^i₁ 1 … 0^iₙ 1`.

* `FirstOrder.Language.Formula.HasSOPOneIn.hasTreePropertyIn`,
  `FirstOrder.Language.Theory.HasSOPOne.hasTreeProperty`: a formula with SOP₁ has the tree property.
* `FirstOrder.Language.Theory.IsSimple.isNSOP1`: a simple theory is NSOP₁.
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- A formula with the property SOP₁ has the tree property. The proof gives the number `k = 2`: any
two of the formulas that belong to the successors of a node are inconsistent. -/
theorem Formula.HasSOPOneIn.hasTreePropertyIn {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : φ.HasSOPOneIn M) : φ.HasTreePropertyIn M := by
  obtain ⟨b, hpath, hsplit⟩ := h
  -- the sequence `i₁, …, iₙ` of numbers becomes the sequence `0^i₁ 1 … 0^iₙ 1`
  let f : List ℕ → List Bool := fun s => s.flatMap fun i => List.replicate i false ++ [true]
  have hf (s t : List ℕ) : f (s ++ t) = f s ++ f t := List.flatMap_append
  have hf' (s : List ℕ) (i : ℕ) : f (s ++ [i]) = f s ++ List.replicate i false ++ [true] := by
    rw [hf, List.append_assoc]
    exact congrArg _ (List.append_nil _)
  have key {s : List ℕ} {i j : ℕ} (hij : i < j) :
      f s ++ List.replicate i false ++ [false] <+: f (s ++ [j]) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine ⟨List.replicate k false ++ [true], ?_⟩
    rw [hf', show i + k + 1 = i + (1 + k) by omega, List.replicate_add, List.replicate_add]
    simp
  refine ⟨2, fun s => b (f s), fun s I hI => ?_, fun s => ?_⟩
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hI
    rintro ⟨a, ha⟩
    have hi := ha i (by simp)
    have hj := ha j (by simp)
    rcases hij.lt_or_gt with h | h
    · exact hsplit _ _ (key h) ⟨a, hj, hf' s i ▸ hi⟩
    · exact hsplit _ _ (key h) ⟨a, hi, hf' s j ▸ hj⟩
  · obtain ⟨a, ha⟩ := hpath (f s)
    refine ⟨a, fun t ⟨r, hr⟩ _ => ha _ ⟨f r, ?_⟩⟩
    rw [← hf, hr]

namespace Theory

variable {T : L.Theory} {φ : L.Formula (α ⊕ β)}

theorem HasSOPOne.hasTreeProperty (h : T.HasSOPOne φ) : T.HasTreeProperty φ :=
  let ⟨M, h₁, h₂, h₃, h₄⟩ := h
  ⟨M, h₁, h₂, h₃, h₄.hasTreePropertyIn⟩

/-- **A simple theory is NSOP₁.** -/
theorem IsSimple.isNSOP1 (h : T.IsSimple) : T.IsNSOP1 := fun m n φ hφ => h m n φ hφ.hasTreeProperty

end Theory

end FirstOrder.Language
