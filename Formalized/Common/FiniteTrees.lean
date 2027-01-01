module

public import Formalized.Common.Forking
import Formalized.Common.FinitelyManyFormulas

/-!
# Trees of finite height for the tree property

* `FirstOrder.Language.Theory.hasTreeProperty_of_forall`: if a formula has trees of any finite
  height in models of a theory, with one number `k`, then it has the tree property. This is a
  consequence of the compactness theorem.
-/

@[expose] public section

universe u v

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- If a formula has trees of any finite height in models of `T`, with one number `k`, then it has
the tree property in `T`. -/
theorem Theory.hasTreeProperty_of_forall {T : L.Theory} {m n : ℕ}
    {φ : L.Formula (Fin m ⊕ Fin n)} (k : ℕ)
    (h : ∀ r : ℕ, ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
      (b : List ℕ → Fin n → M), (∀ s : List ℕ, s.length < r → ∀ I : Finset ℕ, I.card = k →
        ¬∃ a : Fin m → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
      ∀ s : List ℕ, s.length ≤ r → ∃ a : Fin m → M, ∀ t, t <+: s → t ≠ [] →
        φ.Realize (Sum.elim a (b t))) : T.HasTreeProperty φ := by
  classical
  -- the formulas which say that one of the conditions fails
  let θ : (List ℕ × {I : Finset ℕ // I.card = k}) ⊕ List ℕ → L.Formula (List ℕ × Fin n) := fun i =>
    match i with
    | .inl (s, I) => Formula.iExs (Fin m) (Formula.iInf fun i : I.1 =>
        φ.relabel (Sum.elim Sum.inr fun j => Sum.inl (s ++ [i.1], j)))
    | .inr s => (Formula.iExs (Fin m) (Formula.iInf fun i : Fin s.length =>
        φ.relabel (Sum.elim Sum.inr fun j => Sum.inl (s.take (i + 1), j)))).not
  by_contra hno
  obtain ⟨S, hS⟩ := Theory.exists_finset_forall_exists_realize (T := T) θ fun N x => by
    by_contra hx
    refine hno ⟨N, inferInstance, inferInstance, inferInstance, k, fun s j => x (s, j),
      fun s I hI => ?_, fun s => ?_⟩
    · rintro ⟨a, ha⟩
      refine hx ⟨.inl (s, ⟨I, hI⟩), Formula.realize_iExs.2 ⟨a, Formula.realize_iInf.2 fun i => ?_⟩⟩
      rw [Formula.realize_relabel, Sum.comp_elim]
      exact ha i.1 i.2
    · by_contra hs
      refine hx ⟨.inr s, Formula.realize_not.2 fun hs' => hs ?_⟩
      obtain ⟨a, ha⟩ := Formula.realize_iExs.1 hs'
      refine ⟨a, fun t ht hne => ?_⟩
      have hpos := List.length_pos_iff.2 hne
      have hle := ht.length_le
      obtain ⟨i, hi⟩ : ∃ i : Fin s.length, t = s.take (i + 1) :=
        ⟨⟨t.length - 1, by omega⟩, by
          rw [show t.length - 1 + 1 = t.length by omega]
          exact List.prefix_iff_eq_take.1 ht⟩
      have := Formula.realize_iInf.1 ha i
      rw [Formula.realize_relabel, Sum.comp_elim, ← hi] at this
      exact this
  -- a tree that is higher than all nodes that occur in finitely many of these formulas
  obtain ⟨M, _, _, _, b, hb, hb'⟩ := h (S.sup (Sum.elim (fun p => p.1.length) List.length) + 1)
  obtain ⟨i, hi, hx⟩ := hS (.of T M) fun p => b p.1 p.2
  have hlen := Finset.le_sup (f := Sum.elim (fun p => p.1.length) List.length) hi
  rcases i with ⟨s, I⟩ | s
  · obtain ⟨a, ha⟩ := Formula.realize_iExs.1 hx
    refine hb s (Nat.lt_succ_of_le hlen) I.1 I.2 ⟨a, fun i hi => ?_⟩
    have := Formula.realize_iInf.1 ha ⟨i, hi⟩
    rwa [Formula.realize_relabel, Sum.comp_elim] at this
  · obtain ⟨a, ha⟩ := hb' s (Nat.le_succ_of_le hlen)
    refine Formula.realize_not.1 hx (Formula.realize_iExs.2 ⟨a, Formula.realize_iInf.2 fun i => ?_⟩)
    rw [Formula.realize_relabel, Sum.comp_elim]
    refine ha _ (List.take_prefix _ _) fun h => ?_
    have := congrArg List.length h
    rw [List.length_take, List.length_nil] at this
    omega

end FirstOrder.Language
