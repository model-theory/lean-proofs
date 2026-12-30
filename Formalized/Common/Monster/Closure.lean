module

public import Formalized.Common.Monster.Types
public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure

/-!
# Definable and algebraic closure in monster models

Let `𝕄` be a `κ`-monster model (`FirstOrder.Language.IsMonster`) for an infinite cardinal `κ`, and
let `A` be a set of fewer than `κ` elements of `𝕄`. The definable closure `L.dcl 𝕄 A` and the
algebraic closure `L.acl 𝕄 A` are the ones of PaperLib: `b` lies in `dcl A` if `{b}` is definable
over `A`, and in `acl A` if `b` lies in a finite set that is definable over `A`.

* `FirstOrder.Language.IsMonster.mem_dcl_iff_forall_equiv`: `b` lies in `dcl A` if and only if every
  automorphism over `A` fixes `b`.
* `FirstOrder.Language.IsMonster.mem_acl_tfae`: `b` lies in `acl A` if and only if the orbit of `b`
  under the automorphisms over `A` is finite, and if and only if this orbit has fewer than `κ`
  elements. For finite tuples see `FirstOrder.Language.IsMonster.forall_mem_acl_tfae`.

Neumann's lemma on disjoint copies of a set is in `Formalized.Common.Monster.Neumann`. The size of
definable sets, of algebraic closures and of elementary substructures is treated in
`Formalized.Common.Monster.Size`.
-/

public section

universe u v w u₁

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {κ : Cardinal.{w}}

namespace IsMonster

variable {𝕄 : Type w} [L.Structure 𝕄] {A : Set 𝕄}

/-- **Definable closure.** An element `b` of a monster model lies in the definable closure of the
set `A` of fewer than `κ` elements if and only if every automorphism over `A` fixes `b`. -/
theorem mem_dcl_iff_forall_equiv (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ) {b : 𝕄} :
    b ∈ L.dcl 𝕄 A ↔ ∀ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) → σ b = b := by
  refine ⟨fun hb σ hσ => σ.dcl_pointwise_fixpoint hσ hb, fun hb => ?_⟩
  refine h.definable₁_of_invariant hκ hA (Set.Definable.singleton_of_mem L (Set.mem_univ b)) ?_
  rintro σ hσ _ rfl
  exact hb σ hσ

/-- If `b` does not lie in the algebraic closure of `A`, then some automorphism over `A` moves `b`
out of a given set `C` of fewer than `κ` elements. -/
theorem exists_equiv_notMem (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ) {b : 𝕄}
    (hb : b ∉ L.acl 𝕄 A) {C : Set 𝕄} (hC : #C < κ) :
    ∃ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) ∧ σ b ∉ C := by
  classical
  -- realize the type of `b` over `A` by an element outside `C`
  let 𝓩 : Set (Set (Fin 1 → 𝕄)) := {Z | A.Definable L Z ∧ (fun _ => b) ∈ Z}
  let F : 𝓩 ⊕ C → Set (Fin 1 → 𝕄) := Sum.elim (↑) fun c => {x | x 0 = c}ᶜ
  obtain ⟨x, hx⟩ : (⋂ i, F i).Nonempty := by
    refine h.isSaturated.iInter_nonempty hκ (A := ↑(A ∪ C))
      ((mk_union_le A C).trans_lt (add_lt_of_lt hκ hA hC)) (lift_mk_lt_of_finite hκ) ?_ fun s => ?_
    · rintro (Z | c)
      · exact Z.2.1.mono Set.subset_union_left
      · exact (Set.Definable.singleton_of_mem L (Set.mem_union_right A c.2)).compl
    · let Z₀ : Set (Fin 1 → 𝕄) := ⋂ Z ∈ s.toLeft, (Z : Set (Fin 1 → 𝕄))
      have hZ₀ : A.Definable L Z₀ := Set.definable_biInter_finset (fun Z : 𝓩 => Z.2.1) _
      have hinf : ({c : 𝕄 | (fun _ => c) ∈ Z₀}).Infinite := fun hfin => by
        refine hb ⟨_, ?_, hfin, Set.mem_iInter₂.2 fun Z _ => Z.2.2⟩
        have : {x : Fin 1 → 𝕄 | x 0 ∈ {c | (fun _ => c) ∈ Z₀}} = Z₀ := Set.ext fun x =>
          iff_of_eq (congrArg (· ∈ Z₀) (funext fun i => by rw [Subsingleton.elim i 0]))
        rwa [Set.Definable₁, this]
      obtain ⟨c, hc, hcs⟩ := hinf.exists_notMem_finset (s.toRight.image (↑))
      refine ⟨fun _ => c, Set.mem_iInter₂.2 ?_⟩
      rintro (Z | d) hi
      · exact Set.mem_iInter₂.1 hc Z (Finset.mem_toLeft.2 hi)
      · rintro (rfl : c = d)
        exact hcs (Finset.mem_image_of_mem _ (Finset.mem_toRight.2 hi))
  rw [Set.mem_iInter] at hx
  have hbx : L.SameTypeOver A (fun _ => b) x := sameTypeOver_iff_forall_definable.2 fun Z hZ => by
    by_cases hbZ : (fun _ => b) ∈ Z
    · exact iff_of_true hbZ (hx (.inl ⟨Z, hZ, hbZ⟩))
    · exact iff_of_false hbZ (hx (.inl ⟨Zᶜ, hZ.compl, hbZ⟩))
  obtain ⟨σ, hσ, hσb⟩ := (h.sameTypeOver_iff_of_finite hκ hA).1 hbx
  exact ⟨σ, hσ, fun hC => hx (.inr ⟨σ b, hC⟩) (hσb 0).symm⟩

/-- **Algebraic closure.** For an element `b` of a monster model and a set `A` of fewer than `κ`
elements the following are equivalent:

1. `b` lies in the algebraic closure of `A`, that is, in a finite set that is definable over `A`;
2. the orbit of `b` under the automorphisms over `A` is finite;
3. the orbit of `b` under the automorphisms over `A` has fewer than `κ` elements. -/
theorem mem_acl_tfae (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (b : 𝕄) :
    List.TFAE [b ∈ L.acl 𝕄 A,
      {c | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) ∧ σ b = c}.Finite,
      #{c | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) ∧ σ b = c} < κ] := by
  tfae_have 1 → 2 := by
    rintro ⟨D, hD, hDfin, hb⟩
    refine hDfin.subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact (Set.Definable.equiv_comp_mem_iff hD σ hσ fun _ => b).2 hb
  tfae_have 2 → 3 := fun hfin => hfin.mk_lt_aleph0.trans_le hκ
  tfae_have 3 → 1 := by
    intro hlt
    by_contra hb
    obtain ⟨σ, hσ, hσb⟩ := h.exists_equiv_notMem hκ hA hb hlt
    exact hσb ⟨σ, hσ, rfl⟩
  tfae_finish

theorem mem_acl_iff_finite_orbit (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ) {b : 𝕄} :
    b ∈ L.acl 𝕄 A ↔ {c | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) ∧ σ b = c}.Finite :=
  (h.mem_acl_tfae hκ hA b).out 1 2

theorem mem_acl_iff_mk_orbit_lt (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ) (hA : #A < κ) {b : 𝕄} :
    b ∈ L.acl 𝕄 A ↔ #{c | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) ∧ σ b = c} < κ :=
  (h.mem_acl_tfae hκ hA b).out 1 3

/-- **Algebraic closure**, for a finite tuple `b`. The following are equivalent:

1. each `b i` lies in the algebraic closure of `A`;
2. `b` lies in a finite set of tuples that is definable over `A`;
3. the orbit of `b` under the automorphisms over `A` is finite;
4. the orbit of `b` under the automorphisms over `A` has fewer than `κ` elements. -/
theorem forall_mem_acl_tfae {ι : Type u₁} [Finite ι] (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ ≤ κ)
    (hA : #A < κ) (b : ι → 𝕄) :
    List.TFAE [∀ i, b i ∈ L.acl 𝕄 A,
      ∃ X : Set (ι → 𝕄), A.Definable L X ∧ X.Finite ∧ b ∈ X,
      {c | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) ∧ σ ∘ b = c}.Finite,
      #{c | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) ∧ σ ∘ b = c} < lift.{u₁} κ] := by
  tfae_have 1 → 2 := by
    intro hb
    choose D hD hDfin hbD using hb
    refine ⟨{x | ∀ i, x i ∈ D i}, ?_, Set.Finite.pi' hDfin, hbD⟩
    rw [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite fun i => (hD i).preimage_comp fun _ : Fin 1 => i
  tfae_have 2 → 3 := by
    rintro ⟨X, hX, hXfin, hb⟩
    refine hXfin.subset ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact (hX.equiv_comp_mem_iff σ hσ b).2 hb
  tfae_have 3 → 4 := fun hfin => hfin.mk_lt_aleph0.trans_le (aleph0_le_lift.2 hκ)
  tfae_have 4 → 1 := by
    intro hlt i
    refine ((h.mem_acl_tfae hκ hA (b i)).out 3 1).1 ?_
    have hsub : {c | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) ∧ σ (b i) = c} ⊆
        (fun c : ι → 𝕄 => c i) ''
          {c | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) ∧ σ ∘ b = c} := by
      rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨σ ∘ b, ⟨σ, hσ, rfl⟩, rfl⟩
    have hlt' := lift_lt.{_, w}.2 hlt
    rw [lift_lift] at hlt'
    exact lift_lt.{_, max u₁ w}.1
      (((lift_le.2 (mk_le_mk_of_subset hsub)).trans mk_image_le_lift).trans_lt hlt')
  tfae_finish

end IsMonster

end FirstOrder.Language
