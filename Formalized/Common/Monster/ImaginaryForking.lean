module

public import Formalized.Common.Monster.Imaginary
public import Formalized.Common.NSOP1.ForkingCalculus
import Formalized.Vendor.PaperLib.GroupTheory.NeumannSeparation
import Formalized.Common.AutomorphismGroup
import Formalized.Common.Hyperimaginary.Forking
import Formalized.Common.Hyperimaginary.Simple

/-!
# Imaginary elements and forking

Let `𝕄` be a monster model of an arbitrary theory, and let `A`, `B` and `D` be small sets.

* `FirstOrder.Language.exists_seq_disjoint_image`: Neumann's lemma for imaginary elements: a finite
  set of imaginary elements that are not algebraic over `A` has infinitely many pairwise disjoint
  images under automorphisms over `A`.
* `FirstOrder.Language.mem_aclEq_of_forkIndep`: if `D` is independent from `B` over `A`, then every
  imaginary element that is algebraic over `A ∪ D` and over `A ∪ B` is algebraic over `A`.
-/

@[expose] public section

universe u v w u₁

open Set Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- A definable set of `n`-tuples is given by a formula with a finite tuple of parameters. -/
theorem _root_.Set.Definable.exists_formula_fin {M : Type w} [L.Structure M] {A : Set M} {n : ℕ}
    {X : Set (Fin n → M)} (hX : A.Definable L X) :
    ∃ (m : ℕ) (d : Fin m → M) (φ : L.Formula (Fin n ⊕ Fin m)), (∀ i, d i ∈ A) ∧
      X = {x | φ.Realize (Sum.elim x d)} := by
  obtain ⟨n', m, f, d, φ, -, hd, rfl⟩ := hX.exists_fin
  refine ⟨m, d, φ.relabel (Sum.map f id), hd, ?_⟩
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map]
  rfl

variable {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄] [BigMonster L κ 𝕄]
  [RegularUncountable κ] {A B D : Set 𝕄}

open scoped AutGroup in
omit [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- **Neumann's lemma for imaginary elements.** A finite set of imaginary elements that have
infinitely many conjugates over `A` has infinitely many pairwise disjoint images under
automorphisms over `A`. -/
theorem exists_seq_disjoint_image {Δ : Set (Imaginary L 𝕄)} (hΔ : Δ.Finite)
    (h : ∀ e ∈ Δ, {e' | ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ e.map σ = e'}.Infinite) :
    ∃ σ : ℕ → 𝕄 ≃[L] 𝕄, (∀ i, (σ i).Fixes A) ∧
      ∀ i j, i < j → Disjoint (Imaginary.map (σ i) '' Δ) (Imaginary.map (σ j) '' Δ) := by
  classical
  let G : Subgroup (𝕄 ≃[L] 𝕄) :=
    { carrier := {σ | σ.Fixes A}
      mul_mem' := fun hσ hτ => Equiv.Fixes.comp hσ hτ
      one_mem' := Equiv.Fixes.refl A
      inv_mem' := fun hσ => Equiv.Fixes.symm hσ }
  let _ : MulAction (𝕄 ≃[L] 𝕄) (Imaginary L 𝕄) :=
    { smul := Imaginary.map
      one_smul := Imaginary.map_refl
      mul_smul := fun σ τ e => (e.map_map τ σ).symm }
  refine exists_seq_of_forall_finset_exists (fun σ : 𝕄 ≃[L] 𝕄 => σ.Fixes A)
    (fun σ τ => Disjoint (Imaginary.map σ '' Δ) (Imaginary.map τ '' Δ)) fun s _ => ?_
  have h' (e : Imaginary L 𝕄) (he : e ∈ Δ) : (MulAction.orbit G e).Infinite := fun hfin =>
    h e he (hfin.subset fun _ ⟨σ, hσ, hσe⟩ => ⟨⟨σ, hσ⟩, hσe⟩)
  obtain ⟨g, hg⟩ := PaperLib.MulAction.exists_disjoint_smul_of_infinite_orbit_on (G := G) (Γ := Δ)
    (Δ := ⋃ σ ∈ s, Imaginary.map σ '' Δ) h' hΔ (s.finite_toSet.biUnion fun σ _ => hΔ.image _)
  refine ⟨g.1, g.2, fun σ hσ => (hg.mono_right ?_).symm⟩
  exact subset_biUnion_of_mem (u := fun σ => Imaginary.map σ '' Δ) (Finset.mem_coe.2 hσ)

/-- The formula that is used in the proof of `mem_aclEq_of_forkIndep`: let `φ(x; b)` and `ψ(x; d)`
define sets of `n`-tuples. We consider the pairs `(d, b)` such that these sets have a common element
and the second one does not meet `l + 1` different classes of the sort `S`. -/
theorem exists_formula_common (S : ImaginarySort L 𝕄) {m m' : ℕ}
    (φ : L.Formula (Fin S.arity ⊕ Fin m)) (ψ : L.Formula (Fin S.arity ⊕ Fin m')) (l : ℕ) :
    ∃ χ : L.Formula (Fin m' ⊕ Fin m), ∀ (d : Fin m' → 𝕄) (b : Fin m → 𝕄),
      χ.Realize (Sum.elim d b) ↔
        (∃ x, φ.Realize (Sum.elim x b) ∧ ψ.Realize (Sum.elim x d)) ∧
          ¬ ∃ x : Fin (l + 1) → Fin S.arity → 𝕄, (∀ i, ψ.Realize (Sum.elim (x i) d)) ∧
            ∀ i j, i ≠ j → ¬ S.rel (x i) (x j) := by
  have real {α β : Type} (θ : L.Formula α) (f : α → β) :
      (∅ : Set 𝕄).Definable L {v : β → 𝕄 | θ.Realize (v ∘ f)} :=
    empty_definable_iff.2 ⟨θ.relabel f, by ext; simp [Formula.realize_relabel]⟩
  have h₁ : (∅ : Set 𝕄).Definable L {w : Fin m' ⊕ Fin m → 𝕄 | ∃ x : Fin S.arity → 𝕄,
      Sum.elim w x ∈ {v : (Fin m' ⊕ Fin m) ⊕ Fin S.arity → 𝕄 |
        φ.Realize (v ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) ∧
          ψ.Realize (v ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))}} :=
    Definable.exists_tuple ((real φ _).inter (real ψ _))
  have h₂ : (∅ : Set 𝕄).Definable L {w : Fin m' ⊕ Fin m → 𝕄 |
      ∃ x : Fin (l + 1) × Fin S.arity → 𝕄, Sum.elim w x ∈
        (⋂ i, {v : (Fin m' ⊕ Fin m) ⊕ Fin (l + 1) × Fin S.arity → 𝕄 |
          ψ.Realize (v ∘ Sum.elim (fun k => Sum.inr (i, k)) (Sum.inl ∘ Sum.inl))}) ∩
        ⋂ p : {p : Fin (l + 1) × Fin (l + 1) // p.1 ≠ p.2},
          {v | S.rel (fun k => v (Sum.inr (p.1.1, k))) fun k => v (Sum.inr (p.1.2, k))}ᶜ} := by
    refine Definable.exists_tuple (.inter ?_ ?_)
    · exact definable_iInter_of_finite fun i => real ψ _
    · refine definable_iInter_of_finite fun p => .compl ?_
      exact S.definable.preimage_comp
        (Sum.elim (fun k => Sum.inr (p.1.1, k)) fun k => Sum.inr (p.1.2, k))
  obtain ⟨χ, hχ⟩ := empty_definable_iff.1 (h₁.inter h₂.compl)
  refine ⟨χ, fun d b => ?_⟩
  refine (iff_of_eq (congrArg (Sum.elim d b ∈ ·) hχ.symm)).trans (and_congr ?_ (not_congr ?_))
  · refine exists_congr fun x => and_congr (iff_of_eq (congrArg _ ?_)) (iff_of_eq (congrArg _ ?_))
    all_goals
      ext i
      obtain i | i := i <;> rfl
  · constructor
    · rintro ⟨x, hx, hx'⟩
      refine ⟨fun i k => x (i, k), fun i => ?_, fun i j hij => mem_iInter.1 hx' ⟨(i, j), hij⟩⟩
      convert mem_iInter.1 hx i using 1
      refine iff_of_eq (congrArg _ ?_)
      ext i
      obtain i | i := i <;> rfl
    · rintro ⟨x, hx, hx'⟩
      refine ⟨fun p => x p.1 p.2, mem_iInter.2 fun i => ?_,
        mem_iInter.2 fun p => hx' _ _ p.2⟩
      change ψ.Realize _
      convert hx i using 1
      ext i
      obtain i | i := i <;> rfl

/-- Let `D` be independent from `B` over `A`. Then every imaginary element that is algebraic over
`A ∪ D` and over `A ∪ B` is algebraic over `A`. This holds in every theory. -/
theorem mem_aclEq_of_forkIndep [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ D]
    (h : L.ForkIndep A D B) {e : Imaginary L 𝕄} (hD : e ∈ L.aclEq (A ∪ D))
    (hB : e ∈ L.aclEq (A ∪ B)) : e ∈ L.aclEq A := by
  by_contra he
  have he' := mt mem_aclEq_iff.2 he
  -- finite sets of classes that contain `e` and are definable over `A ∪ B` and over `A ∪ D`
  obtain ⟨X, hX, heX, hX'⟩ := exists_definable_of_finite (mem_aclEq_iff.1 hB)
  obtain ⟨Y, hY, heY, hY'⟩ := exists_definable_of_finite (mem_aclEq_iff.1 hD)
  have hXfin : (Imaginary.of e.sort '' X).Finite := (mem_aclEq_iff.1 hB).subset fun _ ⟨x, hx, h⟩ =>
    h ▸ hX' x hx
  have hYfin : (Imaginary.of e.sort '' Y).Finite := (mem_aclEq_iff.1 hD).subset fun _ ⟨x, hx, h⟩ =>
    h ▸ hY' x hx
  obtain ⟨m, b, φ, hb, rfl⟩ := hX.exists_formula_fin
  obtain ⟨m', d, ψ, hd, rfl⟩ := hY.exists_formula_fin
  obtain ⟨χ, hχ⟩ := exists_formula_common e.sort φ ψ hYfin.toFinset.card
  -- the formula `χ(z; b)` is true for `d`
  have hd' : χ.Realize (Sum.elim d b) := by
    refine (hχ d b).2 ⟨⟨e.rep, heX, heY⟩, ?_⟩
    rintro ⟨x, hx, hx'⟩
    have : Function.Injective fun i => (⟨Imaginary.of e.sort (x i), hYfin.mem_toFinset.2
        ⟨x i, hx i, rfl⟩⟩ : hYfin.toFinset) := fun i j hij => by
      by_contra hne
      exact hx' i j hne (Imaginary.of_eq_of.1 (congrArg Subtype.val hij))
    have := Fintype.card_le_of_injective _ this
    simp at this
  -- it divides over `A`, because there are conjugates of `b` for which the sets are disjoint
  obtain ⟨σ, hσ, hdisj⟩ := exists_seq_disjoint_image (A := A) hXfin (by
    rintro _ ⟨x, hx, rfl⟩ hfin
    obtain ⟨τ, hτ, hτx⟩ := hX' x hx
    have hτA := hτ.mono subset_union_left
    refine he' (hfin.subset ?_)
    rintro _ ⟨ρ, hρ, rfl⟩
    refine ⟨ρ.comp τ.symm, hρ.comp hτA.symm, ?_⟩
    rw [← hτx, Imaginary.map_map]
    congr 1
    ext x
    simp)
  have hdiv : χ.Divides b A := by
    refine Formula.divides_of_forall_sameTypeOver (hYfin.toFinset.card + 1) (fun i => σ i ∘ b)
      (fun i => ((σ i).sameTypeOver (hσ i) b).symm) fun s hs => ?_
    rintro ⟨z, hz⟩
    have : Nonempty (Fin e.sort.arity → 𝕄) := ⟨e.rep⟩
    choose! x hx using fun i hi => ((hχ _ _).1 (hz i hi)).1
    obtain ⟨i₀, hi₀⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    let g := s.equivFinOfCardEq hs
    refine ((hχ _ _).1 (hz i₀ hi₀)).2 ⟨fun i => x (g.symm i), fun i => (hx _ (g.symm i).2).2, ?_⟩
    have key (i : ℕ) (hi : i ∈ s) : Imaginary.of e.sort (x i) ∈ Imaginary.map (σ i) ''
        (Imaginary.of e.sort '' {x | φ.Realize (Sum.elim x b)}) := by
      refine ⟨_, ⟨(σ i).symm ∘ x i, ?_, rfl⟩, ?_⟩
      · exact (Equiv.realize_sumElim_symm (σ i) (x i) b).2 (hx i hi).1
      · rw [Imaginary.map_of, Equiv.comp_symm_comp]
    have hne (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) : ¬ e.sort.rel (x i) (x j) :=
      fun h => disjoint_left.1 (hdisj i j hij) (key i hi) (Imaginary.of_eq_of.2 h ▸ key j hj)
    intro i j hij
    have hij' : (g.symm i : ℕ) ≠ g.symm j := fun h => hij (g.symm.injective (Subtype.ext h))
    obtain h | h := hij'.lt_or_gt
    · exact hne _ _ (g.symm i).2 (g.symm j).2 h
    · exact fun h' => hne _ _ (g.symm j).2 (g.symm i).2 h (e.sort.rel.symm h')
  have h' : L.ForkIndep A (A ∪ D) B := (forkIndep_of_subset subset_rfl B).trans_left
    (by rwa [union_self])
  exact h' χ d b hd hb hd' hdiv.forks

end FirstOrder.Language
