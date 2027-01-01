module

public import Formalized.P0091.StrictOrder
import TauCeti.ModelTheory.Satisfiability

/-!
# A criterion for SOP₃

Let `A(v; p)` and `B(v; p)` be two formulas. Suppose that there are tuples `vᵢ` and `pᵢ` such that,
for all `i < j`, the formulas `A(vᵢ; pⱼ)` and `B(vⱼ; pᵢ)` are true, but `A(v; pᵢ)` and `B(v; pⱼ)` do
not have a common solution `v`. Then the theory has the property SOP₃. This is Lemma 2.3 of
A. Chernikov, *SOP₂ = SOP₃*, arXiv:2608.13291. It is enough that there are finite sequences of this
kind of every length.

* `FirstOrder.Language.Theory.HasStrongOrderProperty.of_finite`: a formula has the property SOPₙ if
  there are forward chains of every finite length, and no closed walks of length `n`.
* `FirstOrder.Language.Theory.HasStrongOrderProperty.three_of_finite`: the criterion.
-/

@[expose] public section

universe u v u₁ u₂

namespace FirstOrder.Language.Theory.HasStrongOrderProperty

variable {L : Language.{u, v}} {T : L.Theory} {M : Type (max u v)} [L.Structure M] [Nonempty M]
  [M ⊨ T]

/-- Let `R(z; z')` be a formula without closed walks of length `n`. If in a model of `T` there are
finite sequences of every length such that `R(dᵢ; dⱼ)` is true for all `i < j`, then `T` has the
property SOPₙ. -/
theorem of_finite {V : Type u₁} [Finite V] (R : L.Formula (V ⊕ V)) {n : ℕ}
    (hR : ∀ (N : Type (max u v)) [L.Structure N], ¬ ∃ a : ℕ → V → N, a n = a 0 ∧
      ∀ i < n, R.Realize (Sum.elim (a i) (a (i + 1))))
    (h : ∀ k : ℕ, ∃ d : ℕ → V → M, ∀ i j, i < j → j < k → R.Realize (Sum.elim (d i) (d j))) :
    T.HasStrongOrderProperty n := by
  classical
  obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin V
  let R' : L.Formula (Fin m ⊕ Fin m) := R.relabel (Sum.map ε ε)
  have hR' {N : Type (max u v)} [L.Structure N] (a a' : Fin m → N) :
      R'.Realize (Sum.elim a a') ↔ R.Realize (Sum.elim (a ∘ ε) (a' ∘ ε)) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map]
  -- an infinite forward chain, by compactness
  obtain ⟨N, x, hx⟩ := exists_modelType_forall_realize_of_finset.{u, v, 0, max u v} (T := T)
    (Set.range fun p : {p : ℕ × ℕ // p.1 < p.2} =>
      R'.relabel (Sum.elim (Prod.mk p.1.1) (Prod.mk p.1.2))) fun s hs => by
    obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ hs)
    obtain ⟨d, hd⟩ := h (t.sup (fun p => p.1.2) + 1)
    refine ⟨ModelType.of T M, fun p => d p.1 (ε.symm p.2), fun χ hχ => ?_⟩
    obtain ⟨⟨⟨i, j⟩, hij⟩, hp, rfl⟩ := Finset.mem_image.1 hχ
    have hj := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun p : {p : ℕ × ℕ // p.1 < p.2} => p.1.2) hp)
    have key := (hR' (N := M) (d i ∘ ε.symm) (d j ∘ ε.symm)).2 (by
      simpa only [Function.comp_assoc, ε.symm_comp_self, Function.comp_id] using hd i j hij hj)
    have e : (fun p : ℕ × Fin m => d p.1 (ε.symm p.2)) ∘ Sum.elim (Prod.mk i) (Prod.mk j) =
        Sum.elim (d i ∘ ε.symm) (d j ∘ ε.symm) := Sum.comp_elim _ _ _
    exact Formula.realize_relabel.2 ((congrArg (fun z => R'.Realize z) e).mpr key)
  refine ⟨m, R', N, inferInstance, inferInstance, inferInstance,
    ⟨fun i y => x (i, y), fun i j hij => ?_⟩, fun ⟨a, ha, h⟩ => ?_⟩
  · have := hx _ ⟨⟨(i, j), hij⟩, rfl⟩
    rwa [Formula.realize_relabel, Sum.comp_elim] at this
  · exact hR N ⟨fun i => a i ∘ ε, by simp only [ha], fun i hi => (hR' _ _).1 (h i hi)⟩

/-- **A criterion for SOP₃.** Let `A(v; p)` and `B(v; p)` be formulas in finitely many variables.
Suppose that in a model of `T` there are for every `k` tuples `vᵢ` and `pᵢ` such that, for all
`i < j < k`, the formulas `A(vᵢ; pⱼ)` and `B(vⱼ; pᵢ)` are true, but `A(v; pᵢ)` and `B(v; pⱼ)` do not
have a common solution `v`. Then `T` has the property SOP₃. -/
theorem three_of_finite {V : Type u₁} {P : Type u₂} [Finite V] [Finite P]
    (A B : L.Formula (V ⊕ P))
    (h : ∀ k : ℕ, ∃ (v : ℕ → V → M) (p : ℕ → P → M), ∀ i j, i < j → j < k →
      A.Realize (Sum.elim (v i) (p j)) ∧ B.Realize (Sum.elim (v j) (p i)) ∧
        ¬ ∃ w : V → M, A.Realize (Sum.elim w (p i)) ∧ B.Realize (Sum.elim w (p j))) :
    T.HasStrongOrderProperty 3 := by
  -- the formula `R((v, p); (v', p'))`
  let R : L.Formula ((V ⊕ P) ⊕ (V ⊕ P)) :=
    A.relabel (Sum.elim (fun x => .inl (.inl x)) fun y => .inr (.inr y)) ⊓
    (B.relabel (Sum.elim (fun x => .inr (.inl x)) fun y => .inl (.inr y)) ⊓
      (Formula.iExs V (A.relabel (Sum.elim .inr fun y => .inl (.inl (.inr y))) ⊓
        B.relabel (Sum.elim .inr fun y => .inl (.inr (.inr y))))).not)
  have hR {N : Type (max u v)} [L.Structure N] (a a' : V ⊕ P → N) : R.Realize (Sum.elim a a') ↔
      A.Realize (Sum.elim (a ∘ .inl) (a' ∘ .inr)) ∧ B.Realize (Sum.elim (a' ∘ .inl) (a ∘ .inr)) ∧
        ¬ ∃ w : V → N, A.Realize (Sum.elim w (a ∘ .inr)) ∧ B.Realize (Sum.elim w (a' ∘ .inr)) := by
    simp only [R, Formula.realize_inf, Formula.realize_relabel, Formula.realize_not,
      Formula.realize_iExs, Sum.comp_elim]
    rfl
  refine of_finite (T := T) (M := M) R (fun N _ ⟨a, ha, h⟩ => ?_) fun k => ?_
  · -- in a closed walk `z₀, z₁, z₂` the tuple `v₀` would satisfy `A(v; p₁)` and `B(v; p₂)`
    have h₀ := (hR _ _).1 (h 0 (by decide))
    have h₁ := (hR _ _).1 (h 1 (by decide))
    have h₂ := (hR _ _).1 (h 2 (by decide))
    rw [show a (2 + 1) = a 0 from ha] at h₂
    exact h₁.2.2 ⟨_, h₀.1, h₂.2.1⟩
  · obtain ⟨v, p, hvp⟩ := h k
    exact ⟨fun i => Sum.elim (v i) (p i), fun i j hij hj => (hR _ _).2 (hvp i j hij hj)⟩

end FirstOrder.Language.Theory.HasStrongOrderProperty
