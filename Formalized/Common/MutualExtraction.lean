module

public import Formalized.Common.Indiscernible
public import Formalized.Common.NSOP1.Sequences

/-!
# Two sequences made mutually indiscernible

Let `a` and `b` be two sequences in a saturated structure and `A` a small set. Then there are
sequences `a'` and `b'` such that each of them is indiscernible over `A` and the other one, and
such that `a'` and `b'` satisfy every formula over `A` that is true for all pairs of an increasing
tuple from `a` and an increasing tuple from `b`
(`FirstOrder.Language.IsSaturated.exists_mutuallyIndiscernible`). In fact it is enough that the
formula is true if all indices of the first tuple are smaller than those of the second one.

This is a form of Lemma 4.2 in P. Simon, *A guide to NIP theories*.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The sequence of pairs that is joined from two increasing sequences in the two halves of
`Fin 2 ×ₗ ℕ` is increasing. -/
theorem strictMono_append_toLex {r s : ℕ} {f : Fin r → ℕ} {g : Fin s → ℕ} (hf : StrictMono f)
    (hg : StrictMono g) :
    StrictMono (Fin.append (fun i => toLex ((0 : Fin 2), f i)) fun j => toLex ((1 : Fin 2), g j) :
      Fin (r + s) → Fin 2 ×ₗ ℕ) := by
  intro x y hxy
  induction x using Fin.addCases with
  | left i =>
    induction y using Fin.addCases with
    | left i' =>
      rw [Fin.append_left, Fin.append_left, Prod.Lex.toLex_lt_toLex]
      have h := Fin.lt_def.1 hxy
      rw [Fin.val_castAdd, Fin.val_castAdd] at h
      exact Or.inr ⟨rfl, hf (Fin.lt_def.2 h)⟩
    | right j =>
      rw [Fin.append_left, Fin.append_right, Prod.Lex.toLex_lt_toLex]
      exact Or.inl (show (0 : Fin 2) < 1 by decide)
  | right j =>
    induction y using Fin.addCases with
    | left i =>
      have h := Fin.lt_def.1 hxy
      rw [Fin.val_natAdd, Fin.val_castAdd] at h
      omega
    | right j' =>
      rw [Fin.append_right, Fin.append_right, Prod.Lex.toLex_lt_toLex]
      have h := Fin.lt_def.1 hxy
      rw [Fin.val_natAdd, Fin.val_natAdd] at h
      exact Or.inr ⟨rfl, hg (Fin.lt_def.2 (by omega))⟩

/-- **Two sequences can be made mutually indiscernible.** The new sequences satisfy every formula
over `A` that is true for all pairs of an increasing tuple from the first sequence and an
increasing tuple of larger indices from the second one. -/
theorem IsSaturated.exists_mutuallyIndiscernible {κ : Cardinal.{w}} (h : L.IsSaturated κ M)
    (hκ : ℵ₀ < κ) {A : Set M} (hA : #A < κ) {γ₁ : Type u₁} {γ₂ : Type u₂}
    (hγ₁ : lift.{w} #γ₁ < lift.{u₁} κ) (hγ₂ : lift.{w} #γ₂ < lift.{u₂} κ) (a : ℕ → γ₁ → M)
    (b : ℕ → γ₂ → M) :
    ∃ (a' : ℕ → γ₁ → M) (b' : ℕ → γ₂ → M),
      L.IsIndiscernibleSeq (A ∪ Set.range (Function.uncurry b')) a' ∧
      L.IsIndiscernibleSeq (A ∪ Set.range (Function.uncurry a')) b' ∧
      ∀ (r s : ℕ) (φ : L.Formula (A ⊕ (Fin r × γ₁ ⊕ Fin s × γ₂))),
        (∀ (f : Fin r → ℕ) (g : Fin s → ℕ), StrictMono f → StrictMono g → (∀ i j, f i < g j) →
          φ.Realize (Sum.elim (fun c : A => (c : M))
            (Sum.elim (fun x => a (f x.1) x.2) fun x => b (g x.1) x.2))) →
        ∀ (f : Fin r → ℕ) (g : Fin s → ℕ), StrictMono f → StrictMono g →
          φ.Realize (Sum.elim (fun c : A => (c : M))
            (Sum.elim (fun x => a' (f x.1) x.2) fun x => b' (g x.1) x.2)) := by
  classical
  let d : ℕ → (γ₁ ⊕ γ₂) → M := fun n => Sum.elim (a n) (b n)
  have : Countable (Fin 2 ×ₗ ℕ) := inferInstanceAs (Countable (Fin 2 × ℕ))
  obtain ⟨c, hc, -, hEM⟩ := h.exists_isIndiscernibleSeq hκ.le hA (lift_mk_sum_lt hκ.le hγ₁ hγ₂) d
    (I := Fin 2 ×ₗ ℕ) (lift_mk_lt_of_countable hκ)
  let rows : Fin 2 → ℕ → (γ₁ ⊕ γ₂) → M := fun i j y => c (toLex (i, j)) y
  have hrows : L.MutuallyIndiscernible A rows :=
    IsIndiscernibleSeq.mutuallyIndiscernible (d := fun s x => c s x.2) (hc.comp_right Prod.snd)
  refine ⟨fun n => rows 0 n ∘ Sum.inl, fun n => rows 1 n ∘ Sum.inr, ?_, ?_, ?_⟩
  · refine ((hrows 0).comp_right Sum.inl).mono (Set.union_subset_union_right _ ?_)
    rintro _ ⟨⟨n, y⟩, rfl⟩
    exact ⟨1, by decide, n, Sum.inr y, rfl⟩
  · refine ((hrows 1).comp_right Sum.inr).mono (Set.union_subset_union_right _ ?_)
    rintro _ ⟨⟨n, y⟩, rfl⟩
    exact ⟨0, by decide, n, Sum.inl y, rfl⟩
  · intro r s φ hφ f g hf hg
    let τ : Fin r × γ₁ ⊕ Fin s × γ₂ → Fin (r + s) × (γ₁ ⊕ γ₂) :=
      Sum.elim (fun x => (Fin.castAdd s x.1, Sum.inl x.2)) fun x => (Fin.natAdd r x.1, Sum.inr x.2)
    obtain ⟨ψ, hψ⟩ : A.Definable L {v : Fin (r + s) × (γ₁ ⊕ γ₂) → M |
        (φ.relabel (Sum.map id τ)).Realize (Sum.elim (↑) v)} :=
      Set.definable_iff_exists_formula_sum.2 ⟨_, rfl⟩
    have hψ' : ∀ v : Fin (r + s) × (γ₁ ⊕ γ₂) → M,
        ψ.Realize v ↔ φ.Realize (Sum.elim (fun c : A => (c : M)) (v ∘ τ)) := by
      intro v
      have := Set.ext_iff.1 hψ v
      rw [Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at this
      exact this.symm
    have key := hEM (r + s) ψ (fun F hF => by
      rw [hψ']
      have := hφ (fun i => F (Fin.castAdd s i)) (fun j => F (Fin.natAdd r j))
        (hF.comp (Fin.strictMono_castAdd s)) (hF.comp (Fin.strictMono_natAdd r))
        fun i j => hF (Fin.lt_def.2 (by rw [Fin.val_natAdd, Fin.val_castAdd]; omega))
      convert this using 2
      funext x
      rcases x with x | x <;> rfl)
      (Fin.append (fun i => toLex ((0 : Fin 2), f i)) fun j => toLex ((1 : Fin 2), g j))
      (strictMono_append_toLex hf hg)
    have := (hψ' _).1 key
    convert this using 2
    funext x
    rcases x with x | x
    · simp [τ, rows]
    · simp [τ, rows]

end FirstOrder.Language
