module

public import Formalized.Common.NIPOneVariable
public import Formalized.Common.VCMinimalMonster

/-!
# Dp-minimal theories do not have the independence property

Let `T` be a complete dp-minimal theory. If a formula `φ(x; y)` with a single variable `x` has the
independence property, then in a saturated model there is an infinite sequence of tuples such that
every finite pattern of truth values of `φ(x; y)` on this sequence is realized. The members with
even indices and the members with odd indices form the two rows of an ICT pattern, which does not
exist. So no formula with a single variable `x` has the independence property, and hence no
formula has it (`Formalized.Common.NIPOneVariable`). See P. Simon, *A guide to NIP theories*,
Observation 4.13.

* `FirstOrder.Language.Theory.IsDpMinimal.isNIP`: the result.
-/

@[expose] public section

open Cardinal

universe u v

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory}

/-- A complete dp-minimal theory does not have the independence property. -/
theorem IsDpMinimal.isNIP (hT : T.IsComplete) (h : T.IsDpMinimal) : T.IsNIP := by
  classical
  refine isNIP_of_forall_one hT fun n φ hφ => ?_
  obtain ⟨M, _, _, _, -⟩ := hφ 0
  obtain ⟨𝕄, _, ⟨f⟩, h𝕄⟩ :=
    FirstOrder.Language.exists_isMonster.{u, v, max u v, 0} (L := L) M (Cardinal.aleph 1)
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have hκ : ℵ₀ < Cardinal.aleph.{max u v} 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.2 zero_lt_one
  have hall : ∀ k, φ.HasIndependencePropertyAt 𝕄 k := fun k => by
    obtain ⟨N, _, _, _, hN⟩ := hφ k
    exact hT.hasIndependencePropertyAt hN 𝕄
  obtain ⟨d, hd⟩ := Formula.exists_seq_of_hasIndependencePropertyAt h𝕄.isSaturated hκ hall
  refine h.not_hasICTPattern 𝕄 ⟨n, n, φ, φ, fun k => d (2 * k), fun l => d (2 * l + 1),
    fun i j s => ?_⟩
  obtain ⟨a, ha⟩ := hd ((insert i s).image (fun k => 2 * k) ∪
    (insert j s).image fun l => 2 * l + 1) {2 * i, 2 * j + 1}
  have ha0 : ![a 0] = a := by
    funext x
    rw [Subsingleton.elim x 0]
    rfl
  have he : ∀ k, k ∈ insert i s → (φ.Realize (Sum.elim ![a 0] (d (2 * k))) ↔ k = i) := by
    intro k hk
    rw [ha0, ha _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have ho : ∀ l, l ∈ insert j s → (φ.Realize (Sum.elim ![a 0] (d (2 * l + 1))) ↔ l = j) := by
    intro l hl
    rw [ha0, ha _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl))]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  refine ⟨a 0, (he i (Finset.mem_insert_self i s)).2 rfl, (ho j (Finset.mem_insert_self j s)).2 rfl,
    fun k hk hki hmem => hki ((he k (Finset.mem_insert_of_mem hk)).1 hmem),
    fun l hl hlj hmem => hlj ((ho l (Finset.mem_insert_of_mem hl)).1 hmem)⟩

end FirstOrder.Language.Theory
