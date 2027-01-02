module

public import Formalized.P0010.BigPair
public import Formalized.P0010.General.DefinableField.Derivative

/-!
# The points of a field whose structure is a big pair

Let `M` be a strongly minimal structure whose elements are points of `K ^ d`, as in
`P0010.BigPair`, and suppose that `M` is a field whose operations are definable without parameters
in `M`. Then `M` is a field with definable points in the sense of `P0010.FieldPoints`
(`P0010.BigPair.exists_fieldPoints`): every operation of `M` is given by a function of points that
is definable in `K`.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language CoordSpace

universe u v u' v' w

namespace P0010.BigPair

variable {L : Language.{u, v}} {K : Type w} [Field K] [TopologicalSpace K] [L.Structure K]
  [DefinableField L K] {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w} [L'.Structure M]
  {d : ℕ} (BP : BigPair L K κ L' M d)

/-- A definable function of two elements of `M` is given by a definable function of points. -/
theorem exists_map₂ {op : M → M → M}
    (hop : L'.DefinableOver (∅ : Set M) fun v : Fin 2 → M => op (v 0) (v 1)) :
    ∃ f : (Fin d → K) × (Fin d → K) → Fin d → K, L.DefinableOver (∅ : Set K) f ∧
      ∀ x y, f (BP.emb x, BP.emb y) = BP.emb (op x y) := by
  classical
  let Q : (Fin 3 → Fin d → K) → Prop := fun z =>
    ∃ x : Fin 3 → M, (∀ i, BP.emb (x i) = z i) ∧ op (x 0) (x 1) = x 2
  have hQ : L.DefinableOver (∅ : Set K) Q := by
    refine BP.definableOver_image (A := ∅) (by simp [crds]) (.eq ?_ (.apply 2))
    exact hop.comp (g := fun x : Fin 3 → M => ![x 0, x 1]) (by fun_prop)
  have huniq (p p' q q' : Fin d → K) (h : Q ![p, p', q]) (h' : Q ![p, p', q']) : q = q' := by
    obtain ⟨x, hx, hxo⟩ := h
    obtain ⟨y, hy, hyo⟩ := h'
    have h₀ : x 0 = y 0 := BP.injective ((hx 0).trans (hy 0).symm)
    have h₁ : x 1 = y 1 := BP.injective ((hx 1).trans (hy 1).symm)
    have h₂ : x 2 = y 2 := by rw [← hxo, ← hyo, h₀, h₁]
    exact (hx 2).symm.trans ((congrArg BP.emb h₂).trans (hy 2))
  let f : (Fin d → K) × (Fin d → K) → Fin d → K := fun p =>
    if h : ∃ q, Q ![p.1, p.2, q] then h.choose else 0
  have hf (p : (Fin d → K) × (Fin d → K)) (h : ∃ q, Q ![p.1, p.2, q]) :
      Q ![p.1, p.2, f p] := by
    have h₁ : f p = h.choose := dite_eq_left h
    rw [h₁]
    exact h.choose_spec
  refine ⟨f, .pi fun j => ?_, fun x y => ?_⟩
  · refine .of_unique (P := fun p c => ∃ q : Fin d → K, Q ![p.1, p.2, q] ∧ q j = c)
      (.exists_tuple (.and (hQ.comp (g := fun z : (((Fin d → K) × (Fin d → K)) × K) ×
        (Fin d → K) => ![z.1.1.1, z.1.1.2, z.2]) ?_) (by fun_prop))) ?_ ?_ ?_
    · refine .pi fun i => ?_
      fin_cases i
      · exact .comp (g := fun z : (((Fin d → K) × (Fin d → K)) × K) × (Fin d → K) => z.1.1)
          .fst (.comp .fst .fst)
      · exact .comp (g := fun z : (((Fin d → K) × (Fin d → K)) × K) × (Fin d → K) => z.1.1)
          .snd (.comp .fst .fst)
      · exact .snd
    · rintro p c c' ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
      rw [huniq _ _ _ _ hq hq']
    · rintro p ⟨c, q, hq, -⟩
      exact ⟨f p, hf p ⟨q, hq⟩, rfl⟩
    · intro p hp
      have h₁ : ¬ ∃ q, Q ![p.1, p.2, q] := fun ⟨q, hq⟩ => hp ⟨q j, q, hq, rfl⟩
      have h₂ : f p = 0 := dite_eq_right h₁
      rw [h₂, Pi.zero_apply]
  · have h : Q ![BP.emb x, BP.emb y, BP.emb (op x y)] :=
      ⟨![x, y, op x y], fun i => by fin_cases i <;> rfl, rfl⟩
    exact huniq _ _ _ _ (hf (BP.emb x, BP.emb y) ⟨_, h⟩) h

/-- If `M` is a field whose operations are definable without parameters, then `M` is a field with
definable points. -/
theorem exists_fieldPoints [Field M] [DefinableField L' M] :
    ∃ P : FieldPoints L K d M, P.emb = BP.emb := by
  obtain ⟨add, h₁, h₁'⟩ := BP.exists_map₂ (op := fun x y => x + y) (by fun_prop)
  obtain ⟨sub, h₂, h₂'⟩ := BP.exists_map₂ (op := fun x y => x - y) (by fun_prop)
  obtain ⟨mul, h₃, h₃'⟩ := BP.exists_map₂ (op := fun x y => x * y) (by fun_prop)
  obtain ⟨div, h₄, h₄'⟩ := BP.exists_map₂ (op := fun x y => x / y) (by
    simp only [div_eq_mul_inv]
    fun_prop)
  exact ⟨⟨BP.d_pos, BP.emb, BP.injective, BP.interior_nonempty, BP.isDefinableSetOver_range_emb,
    add, sub, mul, div, h₁, h₂, h₃, h₄, h₁', h₂', h₃', h₄'⟩, rfl⟩

end P0010.BigPair
