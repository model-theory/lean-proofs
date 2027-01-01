module

public import Formalized.P0109.General.Criterion.Equivariant
public import Formalized.P0109.General.Criterion.FiniteIndex
import Mathlib.Tactic.Group

/-!
# Groups with a definable normal subgroup of finite index

* `exists_interpGroup_of_finiteIndex`: let `C` be a normal subgroup of finite index of an abstract
  group `E`. If `C` is an interpretable group, and the conjugation by every element of `E` is
  definable on `C`, then `E` is an interpretable group. For the proof let `e₁, …, eₖ` be
  representatives of the cosets of `C`. Then `(a, i) ↦ a * eᵢ` is a parametrization of `E` by
  `C × {1, …, k}`, and the multiplication is definable in terms of it.
* `nice_of_normal_finiteIndex`: let `H` be a definable normal subgroup of finite index of the
  interpretable group `Q`. If `H` is `Nice`, then `Q` is `Nice`. For the proof let
  `1 → Γ → E → Q → 1` be a central extension by a finite group. The preimage `C` of `H` in `E` has a
  definable structure, and the conjugation by an element of `E` respects it, because the structure
  is unique.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q}

/-- **Finitely many cosets of an interpretable group.** Let `α : A → E` be a homomorphism from an
interpretable group to an abstract group, whose image is a normal subgroup of finite index. Suppose
that for every `e ∈ E` the relation `α a = e * α b * e⁻¹` is definable. Let `π : E → Q` be a
homomorphism to an interpretable group such that `π ∘ α` is definable. Then `E` is an interpretable
group such that `π` is definable. -/
theorem exists_interpGroup_of_finiteIndex [Nonempty M] {A E : Type w} [Group A] [Group E]
    {DA : L.InterpGroup M A} {α : A →* E} (hn : α.range.Normal) (hfin : α.range.FiniteIndex)
    (hconj : ∀ e : E, letI := plots DA
      L.DefinableOver (univ : Set M) fun p : A × A => α p.1 = e * α p.2 * e⁻¹)
    {π : E →* Q} (hπ : IsDefinableHom DA D (π.comp α)) :
    ∃ DE : L.InterpGroup M E, IsDefinableHom DE D π := by
  have : Infinite M := NoMaxOrder.infinite
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  let := plots DA
  have := isSort_plots DA
  have := definableMul_plots DA
  have : Finite (E ⧸ α.range) := Subgroup.finite_quotient_of_finiteIndex
  let := PlotSpace.discrete L M (E ⧸ α.range)
  have := isSort_discrete L M (E ⧸ α.range)
  -- Representatives of the cosets.
  let e (q : E ⧸ α.range) : E := q.out
  have he (q : E ⧸ α.range) : (e q : E ⧸ α.range) = q := QuotientGroup.out_eq' q
  have h₁ (q q' q'' : E ⧸ α.range) : L.DefinableOver (univ : Set M)
      fun p : (A × A) × A => α p.1.1 * e q * (α p.1.2 * e q') = α p.2 * e q'' := by
    by_cases hc : e q * e q' * (e q'')⁻¹ ∈ α.range
    · obtain ⟨d, hd⟩ := hc
      have h₂ : L.DefinableOver (univ : Set M) fun p : (A × A) × A =>
          ∃ x : A, α x = e q * α p.1.2 * (e q)⁻¹ ∧ α (p.1.1 * x * d) = 1 * α p.2 * 1⁻¹ :=
        .exists_sort (.and ((hconj (e q)).comp (.prodMk .snd (.comp .snd (.comp .fst .fst))))
          ((hconj 1).comp (.prodMk (.mul_group (.mul_group (.comp .fst (.comp .fst .fst)) .snd)
            (.const_sort d)) (.comp .snd .fst))))
      refine (congrArg _ (funext fun p => propext ?_)).mp h₂
      have h₃ (a b c : E) : a * (e q * b * (e q)⁻¹) * (e q * e q' * (e q'')⁻¹) = 1 * c * 1⁻¹ ↔
          a * e q * (b * e q') = c * e q'' := by
        rw [← mul_left_inj (e q''), inv_one, one_mul, mul_one]
        refine iff_of_eq (congrArg (· = c * e q'') ?_)
        group
      constructor
      · rintro ⟨x, hx, hx'⟩
        rwa [← h₃, ← hx, ← hd, ← map_mul, ← map_mul]
      · intro hp
        obtain ⟨x, hx⟩ := hn.conj_mem _ ⟨p.1.2, rfl⟩ (e q)
        exact ⟨x, hx, by rwa [map_mul, map_mul, hx, hd, h₃]⟩
    · refine (congrArg _ (funext fun p => propext ⟨False.elim, fun hp => hc ?_⟩)).mp
        (.const_prop False)
      have h₂ : e q * e q' * (e q'')⁻¹ = e q * (α p.1.2)⁻¹ * (e q)⁻¹ * (α p.1.1)⁻¹ *
          (α p.1.1 * e q * (α p.1.2 * e q')) * (e q'')⁻¹ := by group
      rw [h₂, hp, ← mul_assoc, mul_inv_cancel_right]
      exact mul_mem (mul_mem (hn.conj_mem _ (inv_mem ⟨_, rfl⟩) (e q)) (inv_mem ⟨_, rfl⟩)) ⟨_, rfl⟩
  -- The parametrization.
  let f (x : (E ⧸ α.range) × A) : E := α x.2 * e x.1
  have hf (x : E) : ∃ y ∈ univ, f y = x := by
    obtain ⟨a, ha⟩ : x * (e (x : E ⧸ α.range))⁻¹ ∈ α.range := by
      refine hn.mem_comm ?_
      rw [← QuotientGroup.eq]
      exact he _
    exact ⟨(x, a), mem_univ _, (congrArg (· * _) ha).trans (inv_mul_cancel_right _ _)⟩
  have hmul : L.DefinableOver (univ : Set M) fun p : (((E ⧸ α.range) × A) ×
      ((E ⧸ α.range) × A)) × ((E ⧸ α.range) × A) =>
        (p.1.1 ∈ univ ∧ p.1.2 ∈ univ ∧ p.2 ∈ univ) ∧ f p.1.1 * f p.1.2 = f p.2 := by
    simp only [mem_univ, true_and]
    have h₂ : L.DefinableOver (univ : Set M) fun p : (E ⧸ α.range) × ((E ⧸ α.range) ×
        ((E ⧸ α.range) × ((A × A) × A))) =>
          α p.2.2.2.1.1 * e p.1 * (α p.2.2.2.1.2 * e p.2.1) = α p.2.2.2.2 * e p.2.2.1 :=
      .of_discrete fun q => .of_discrete fun q' => .of_discrete fun q'' => h₁ q q' q''
    exact h₂.comp (g := fun p : (((E ⧸ α.range) × A) × ((E ⧸ α.range) × A)) ×
      ((E ⧸ α.range) × A) =>
        (p.1.1.1, (p.1.2.1, (p.2.1, ((p.1.1.2, p.1.2.2), p.2.2))))) (by fun_prop)
  refine ⟨InterpGroup.ofParam hf hmul, isDefinableHom_iff_plots.2 ?_⟩
  let := plots (InterpGroup.ofParam hf hmul)
  refine .of_graph_sort ?_
  have h₀ : L.DefinableOver (univ : Set M) fun a : A => π (α a) := isDefinableHom_iff_plots.1 hπ
  have h₂ : L.DefinableOver (univ : Set M) fun q : E ⧸ α.range => π (e q) := .discrete_map _
  have h₃ := (InterpGroup.definableOver_ofParam_iff hf hmul (Y := Q)
    (R := fun q x => π x = q)).2 (.and (.const_prop _) (by
      simp only [f, map_mul]
      exact .eq_sort (.mul_group (h₀.comp (.comp .snd .snd)) (h₂.comp (.comp .fst .snd))) .fst))
  exact h₃.comp (g := fun p : E × Q => (p.2, p.1)) (by fun_prop)

/-- If a definable normal subgroup of finite index is `Nice`, then the extensions of the whole group
are definable. -/
theorem isDefinableExt_of_normal_finiteIndex [Nonempty M] {H : Subgroup Q} [hHn : H.Normal]
    [H.FiniteIndex] {hH : D.IsDefinable (H : Set Q)} (h : Nice (D.subgroup H hH))
    {Γ E : Type w} [CommGroup Γ] [Finite Γ] [Group E] {S : GroupExtension Γ E Q}
    (hS : S.inl.range ≤ Subgroup.center E) : IsDefinableExt D S := by
  obtain ⟨DH, hDH⟩ := exists_interpGroup_comap hS h
  -- The conjugation by an element of `E` is definable, because the definable structure is unique.
  have hconj (c : E) : letI := plots DH
      L.DefinableOver (univ : Set M) fun p : H.comap S.rightHom × H.comap S.rightHom =>
        (H.comap S.rightHom).subtype p.1 = c * (H.comap S.rightHom).subtype p.2 * c⁻¹ := by
    refine definableOver_eq_conj hS hDH hDH (finite_ker_comap_subtype S H)
      (finite_ker_comap_subtype S H) c (hR := hH) h.finiteIndexDefinable fun q => ?_
    constructor
    · intro hq
      obtain ⟨x, rfl⟩ := S.rightHom_surjective q
      have hx : c * (c⁻¹ * x * c) * c⁻¹ = x := by group
      refine ⟨⟨⟨x, hq⟩, rfl⟩, ⟨c⁻¹ * x * c, ?_⟩, congrArg S.rightHom hx⟩
      rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
      simpa using hHn.conj_mem _ hq (S.rightHom c)⁻¹
    · rintro ⟨⟨a, rfl⟩, -⟩
      exact a.2
  obtain ⟨DE, hDE⟩ := exists_interpGroup_of_finiteIndex
    (by rw [Subgroup.range_subtype]; infer_instance)
    (by rw [Subgroup.range_subtype]; infer_instance) hconj hDH
  exact isDefinableExt_of_interpGroup hDE

/-- If a definable normal subgroup of finite index is `Nice`, then the whole group is `Nice`. -/
theorem nice_of_normal_finiteIndex {H : Subgroup Q} [H.Normal] [H.FiniteIndex]
    {hH : D.IsDefinable (H : Set Q)} (h : Nice (D.subgroup H hH)) : Nice D := by
  refine ⟨fun Γ E _ _ _ S hS => ?_, finiteIndexDefinable_of_pow h.finiteIndexDefinable
    fun m _ => ⟨0, range (Quotient.out : Q ⧸ H → Q), ?_, fun g => ?_⟩⟩
  · cases isEmpty_or_nonempty M with
    | inl hM => exact isDefinableExt_of_isEmpty
    | inr hM => exact isDefinableExt_of_normal_finiteIndex h hS
  · have : Finite (Q ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    exact finite_range _
  · refine ⟨_, ⟨(g : Q ⧸ H), rfl⟩, Fin.elim0, (g : Q ⧸ H).out⁻¹ * g, ?_, by simp⟩
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' _

end P0109.General
