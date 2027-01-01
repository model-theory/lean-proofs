module

public import Formalized.Common.DividesWith
public import Formalized.P0103.Defs
import Formalized.Common.ElementarilyEquivalentTuples
import Formalized.Common.NTP2
import Formalized.P0103.Definable
import Mathlib.Data.Finset.Fin

/-!
# From dividing for finitely many formulas to dividing

* `FirstOrder.Language.Formula.dividesWith_of_forall_dividesInside`: if `φ(x; b)`
  `(Δ, N, k)`-divides over the small set `C` for all finite sets `Δ` of formulas and all numbers
  `N`, then it `k`-divides over `C`. This is true in a monster model.
* `FirstOrder.Language.exists_forall_dividesWith`: let `T` be a complete theory, and suppose that a
  finite configuration of tuples, in which certain formulas `(Δ, N, k)`-divide, exists for all `Δ`
  and `N` in some model of `T`. Then there is such a configuration in the monster model in which the
  formulas `k`-divide.
-/

@[expose] public section

universe u v w

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {n m k : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}

section

variable {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- **Compactness for one formula.** If the formula `φ(x; b)` `(Δ, N, k)`-divides over the small set
`C` for all finite sets `Δ` of formulas and all numbers `N`, then it `k`-divides over `C`. -/
theorem Formula.dividesWith_of_forall_dividesInside {b : Fin m → 𝕄} {C : Set 𝕄} [SmallerThan κ C]
    (h : ∀ (Δ : Finset (SequenceFormula L (Fin m))) (N : ℕ), φ.DividesInside Δ N k b C univ) :
    φ.DividesWith k b C := by
  classical
  -- the conditions on the tuples `c 0, c 1, …`: they have the type of `b` over `C`, and no `k` of
  -- the formulas `φ(x; c i)` have a common solution
  let I := (Σ s : ℕ, L.Formula (Fin m ⊕ Fin s) × (Fin s → C) × ℕ) ⊕ {s : Finset ℕ // s.card = k}
  let ψ : I → L.Formula ((ℕ × Fin m) ⊕ (C ⊕ Fin m)) := Sum.elim
    (fun p =>
      (p.2.1.relabel (Sum.elim (fun l => .inl (p.2.2.2, l)) fun l => .inr (.inl (p.2.2.1 l)))).iff
        (p.2.1.relabel (Sum.elim (fun l => .inr (.inr l)) fun l => .inr (.inl (p.2.2.1 l)))))
    fun s => ((φ.commonSolution s.1).relabel fun p => .inl (p.1.1, p.2)).not
  obtain ⟨a, ha⟩ := exists_forall_realize_of_finset (κ := κ) (d := Sum.elim ((↑) : C → 𝕄) b)
    (φ := ψ) fun F => by
      -- the formulas in `F` and the numbers that occur in them
      let Δ : Finset (SequenceFormula L (Fin m)) := F.biUnion (Sum.elim
        (fun p => {⟨1, p.1, p.2.1.relabel (Sum.map (fun l => (0, l)) id)⟩}) fun _ => ∅)
      let ν : I → ℕ := Sum.elim (fun p => p.2.2.2) fun s => s.1.sup id
      have hν {i : I} (hi : i ∈ F) : ν i < F.sup ν + 1 := Nat.lt_succ_of_le (Finset.le_sup hi)
      obtain ⟨c, hc, -, h₀, hk⟩ := h Δ (F.sup ν + 1)
      refine ⟨fun p => if hp : p.1 < F.sup ν + 1 then c ⟨p.1, hp⟩ p.2 else b p.2, ?_⟩
      rintro (⟨s, χ, d, i⟩ | s) hi
      · have hi' : i < F.sup ν + 1 := hν hi
        have := hc ⟨1, s, χ.relabel (Sum.map (fun l => (0, l)) id)⟩
          (Finset.mem_biUnion.2 ⟨_, hi, Finset.mem_singleton_self _⟩) (fun l => d l)
          (fun l => (d l).2) (fun _ => ⟨i, hi'⟩) (fun _ => ⟨0, Nat.succ_pos _⟩)
          (Subsingleton.strictMono _) (Subsingleton.strictMono _)
        simp only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, h₀] at this
        simp only [ψ, Sum.elim_inl, Formula.realize_iff, Formula.realize_relabel, Sum.comp_elim]
        convert this using 3 <;> first | rfl | exact funext fun l => dite_eq_left hi'
      · simp only [ψ, Sum.elim_inr, Formula.realize_not, Formula.realize_relabel,
          Formula.realize_commonSolution]
        rintro ⟨x, hx⟩
        have hs {j : ℕ} (hj : j ∈ s.1) : j < F.sup ν + 1 :=
          (Finset.le_sup (f := id) hj).trans_lt (hν hi)
        refine hk (s.1.attachFin fun j hj => hs hj) (by rw [Finset.card_attachFin, s.2])
          ⟨x, fun j hj => ?_⟩
        rw [Finset.mem_attachFin] at hj
        have := hx ⟨j, hj⟩
        simpa [Nat.lt_succ_iff.1 (hs hj)] using this
  refine ⟨fun i l => a (i, l), fun i => conjOver_of_forall_realize fun n' s χ f d hd hχ => ?_,
    fun s hs ⟨x, hx⟩ => ?_⟩
  · have := ha (.inl ⟨s, χ.relabel (Sum.map f id), fun l => ⟨d l, hd l⟩, i⟩)
    simp only [ψ, Sum.elim_inl, Formula.realize_iff, Formula.realize_relabel, Sum.comp_elim,
      Sum.elim_comp_map] at this
    exact this.2 hχ
  · have := ha (.inr ⟨s, hs⟩)
    simp only [ψ, Sum.elim_inr, Formula.realize_not, Formula.realize_relabel,
      Formula.realize_commonSolution] at this
    exact this ⟨x, fun j => hx j j.2⟩

end

/-- Two models of a complete theory are elementarily equivalent. -/
theorem Theory.IsComplete.elementarilyEquivalent {T : L.Theory} (hT : T.IsComplete) (M N : Type*)
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] : M ≅[L] N :=
  elementarilyEquivalent_iff.2 fun φ =>
    (hT.realize_sentence_iff φ M).trans (hT.realize_sentence_iff φ N).symm

/-- **Compactness for configurations.** Let `T` be a complete theory and `𝕄` a monster model of `T`.
Let `V` be a finite set of variables, let `χ` be a formula in these variables, and let `f e` be
tuples of variables and `g e` finite families of variables, for finitely many indices `e`. Suppose
that for every finite set `Δ` of formulas and every number `N` there is a tuple `x` in a model of
`T` that satisfies `χ`, such that for every `e` the formula `φ(x'; x ∘ f e)` `(Δ, N, k)`-divides
over the entries of `x ∘ g e`. Then there is a tuple `x` in `𝕄` that satisfies `χ` such that for
every `e` the formula `φ(x'; x ∘ f e)` `k`-divides over the entries of `x ∘ g e`. -/
theorem exists_forall_dividesWith {T : L.Theory} (hT : T.IsComplete) {𝕄 : Type (max u v)}
    [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] {κ : Cardinal.{max u v}} [BigMonster L κ 𝕄]
    [RegularUncountable κ] {V E : Type} [Finite V] [Finite E] {ζ : E → Type} [∀ e, Finite (ζ e)]
    (χ : L.Formula V) (f : E → Fin m → V) (g : ∀ e, ζ e → V)
    (h : ∀ (Δ : Finset (SequenceFormula L (Fin m))) (N : ℕ),
      ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (x : V → M),
        χ.Realize x ∧ ∀ e, φ.DividesInside Δ N k (x ∘ f e) (range (x ∘ g e)) univ) :
    ∃ x : V → 𝕄, χ.Realize x ∧ ∀ e, φ.DividesWith k (x ∘ f e) (range (x ∘ g e)) := by
  classical
  -- the formula which says that `x` satisfies `χ` and that all formulas `(Δ, N, k)`-divide
  choose δ hδ using fun (e : E) (p : Finset (SequenceFormula L (Fin m)) × ℕ) =>
    φ.exists_forall_realize_iff_dividesInside.{u, v, max u v} p.1 p.2 k (ζ e)
  let θ (p : Finset (SequenceFormula L (Fin m)) × ℕ) : L.Formula V :=
    χ ⊓ Formula.iInf fun e => (δ e p).relabel (Sum.elim (g e) (f e))
  have hθ {M : Type (max u v)} [L.Structure M] [Nonempty M] {p} {x : V → M} : (θ p).Realize x ↔
      χ.Realize x ∧ ∀ e, φ.DividesInside p.1 p.2 k (x ∘ f e) (range (x ∘ g e)) univ := by
    simp only [θ, Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
      Sum.comp_elim, hδ]
  obtain ⟨x, hx⟩ := exists_forall_realize_of_finset (κ := κ) (𝕄 := 𝕄) (d := (Fin.elim0 : Fin 0 → 𝕄))
    (φ := fun p => (θ p).relabel Sum.inl) fun F => by
      obtain ⟨M, _, _, _, x, hχ, hx⟩ := h (F.sup Prod.fst) (F.sup Prod.snd)
      obtain ⟨y, hy⟩ := (hT.elementarilyEquivalent 𝕄 M).exists_forall_realize_iff
        (fun p : F => θ p.1) x
      refine ⟨y, fun p hp => ?_⟩
      rw [Formula.realize_relabel, Sum.elim_comp_inl]
      exact (hy ⟨p, hp⟩).2 (hθ.2 ⟨hχ, fun e => (hx e).mono (Finset.le_sup (f := Prod.fst) hp)
        (Finset.le_sup (f := Prod.snd) hp) Subset.rfl Subset.rfl⟩)
  simp only [Formula.realize_relabel, Sum.elim_comp_inl, hθ] at hx
  exact ⟨x, (hx (∅, 0)).1, fun e =>
    Formula.dividesWith_of_forall_dividesInside (κ := κ) fun Δ N => (hx (Δ, N)).2 e⟩

end FirstOrder.Language
