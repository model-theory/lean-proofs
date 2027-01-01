module

public import Formalized.P0103.Defs
import Formalized.Common.NTP2
import Formalized.Common.UniformlyDefinable

/-!
# Dividing for finitely many formulas is definable

For given `Δ`, `n` and `k` there is one formula which says that `φ(x; b)` `(Δ, n, k)`-divides over
the elements `z₁, …, z_N`. The formula is the same for all structures.

* `FirstOrder.Language.Formula.exists_forall_realize_iff_dividesInside`
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- **Dividing for finitely many formulas is definable.** There is a formula `δ(z; y)` such that in
every structure `δ(z; b)` is true if and only if `φ(x; b)` `(Δ, n, k)`-divides over the set of the
entries of the finite tuple `z`. -/
theorem Formula.exists_forall_realize_iff_dividesInside [Finite α] [Finite β]
    (φ : L.Formula (α ⊕ β)) (Δ : Finset (SequenceFormula L β)) (n k : ℕ) (ζ : Type u₃) [Finite ζ] :
    ∃ δ : L.Formula (ζ ⊕ β), ∀ (M : Type w) [L.Structure M] [Nonempty M] (z : ζ → M) (b : β → M),
      δ.Realize (Sum.elim z b) ↔ φ.DividesInside Δ n k b (range z) univ := by
  classical
  -- the condition on the sequence `c` that shows that `φ(x; b)` divides
  have h : (∅ : L.Theory).UniformlyDefinable fun (M : Theory.ModelType.{u, v, w} ∅)
      (x : (ζ ⊕ β) ⊕ (Fin n × β) → M) =>
        (∀ (θ : Δ) (σ : Fin θ.1.2.1 → ζ) (f g : Fin θ.1.1 ↪o Fin n),
          (θ.1.2.2.Realize (x ∘ Sum.elim (fun p => .inr (f p.1, p.2)) fun l => .inl (.inl (σ l))) ↔
            θ.1.2.2.Realize
              (x ∘ Sum.elim (fun p => .inr (g p.1, p.2)) fun l => .inl (.inl (σ l))))) ∧
        (∀ (i : Fin n) (l : β), i.1 = 0 → x (.inr (i, l)) = x (.inl (.inr l))) ∧
        ∀ s : {s : Finset (Fin n) // s.card = k},
          ¬ (φ.commonSolution s.1).Realize (x ∘ fun p => .inr (p.1.1, p.2)) := by
    refine .and ?_ (.and ?_ ?_)
    · exact .forall_finite fun θ => .forall_finite fun σ => .forall_finite fun f =>
        .forall_finite fun g => .iff
          ((Theory.UniformlyDefinable.of_formula _ (θ.1.2.2.relabel _)).congr
            fun M v => Formula.realize_relabel)
          ((Theory.UniformlyDefinable.of_formula _ (θ.1.2.2.relabel _)).congr
            fun M v => Formula.realize_relabel)
    · exact .forall_finite fun i => .forall_finite fun l =>
        .imp (.const _ _) (.term_eq _ (Term.var _) (Term.var _))
    · exact .forall_finite fun s => .not
        ((Theory.UniformlyDefinable.of_formula _ ((φ.commonSolution s.1).relabel _)).congr
          fun M v => Formula.realize_relabel)
  obtain ⟨δ, hδ⟩ := h.exists_tuple
  refine ⟨δ, fun M _ _ z b => (hδ (Theory.ModelType.of ∅ M) (Sum.elim z b)).trans ?_⟩
  constructor
  · rintro ⟨c, h₁, h₂, h₃⟩
    refine ⟨fun i l => c (i, l), fun θ hθ d hd f g hf hg => ?_, fun _ => trivial,
      fun h => funext fun l => h₂ ⟨0, h⟩ l rfl, fun s hs ⟨a, ha⟩ => h₃ ⟨s, hs⟩ ?_⟩
    · choose σ hσ using hd
      have := h₁ ⟨θ, hθ⟩ σ (OrderEmbedding.ofStrictMono f hf) (OrderEmbedding.ofStrictMono g hg)
      rw [Sum.comp_elim, Sum.comp_elim] at this
      obtain rfl : (fun l => z (σ l)) = d := funext hσ
      exact this
    · exact Formula.realize_commonSolution.2 ⟨a, fun i => ha i i.2⟩
  · rintro ⟨c, h₁, -, h₂, h₃⟩
    refine ⟨fun p => c p.1 p.2, fun θ σ f g => ?_, fun i l hi => ?_, fun s hs => ?_⟩
    · have := h₁ θ.1 θ.2 (z ∘ σ) (fun l => ⟨σ l, rfl⟩) f g f.strictMono g.strictMono
      rw [Sum.comp_elim, Sum.comp_elim]
      exact this
    · have h₀ : 0 < n := hi ▸ i.2
      obtain rfl : i = ⟨0, h₀⟩ := Fin.ext hi
      exact congr_fun (h₂ h₀) l
    · obtain ⟨a, ha⟩ := Formula.realize_commonSolution.1 hs
      exact h₃ s.1 s.2 ⟨a, fun i hi => ha ⟨i, hi⟩⟩

end FirstOrder.Language
