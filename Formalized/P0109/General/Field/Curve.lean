module

public import Formalized.P0109.General.OMinimal.Components
import Formalized.Common.OMinimalFiniteFibers
import Formalized.P0109.General.Field.IntervalLemmas

/-!
# A curve that is injective modulo a subgroup

Let `π` be a definable homomorphism from a definable group `G` to an interpretable group with
infinite image. Then there is a definable curve in `G` on which `π` is injective
(`exists_curve_injOn`).

In general, an o-minimal structure has no definable choice functions, so we cannot take a curve in
the image and lift it to `G`. Instead we use a definable subset of `G` of positive dimension on
which `π` has finite fibres (`FirstOrder.Language.exists_finite_fibers`). It contains a curve, and
a definable map with finite fibres on an interval is injective on a smaller interval
(`exists_Ioo_injOn`).

This curve is the beginning of the way from a group to a definable field (file `OfGroup`). It is
used a second time in the file `Internal`: the universe of the field is a part of the interval on
which the curve is defined, so it is embedded into the group. This relates the field to the group.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G] [HasCoordinates L M G]
  [DefinableMul L M G] {S : Type w} [Group S] [PlotSpace L M S] [IsSort L M S]

/-- **A curve that is injective modulo the kernel of a homomorphism.** -/
theorem exists_curve_injOn {π : G →* S} (hπ : L.DefinableOver (univ : Set M) π)
    (hinf : (range π).Infinite) :
    ∃ (a : M → G) (p q : M), L.DefinableOver (univ : Set M) a ∧ p < q ∧
      InjOn (fun t => π (a t)) (Ioo p q) := by
  have hker : L.IsDefinableSetOver (univ : Set M) (π.ker : Set G) :=
    .eq_sort hπ (.const_sort 1)
  obtain ⟨N, hN⟩ := exists_dimension_eq L M G
  obtain ⟨k, -, hk⟩ := hN (π.ker : Set G) ⟨1, one_mem _⟩
  -- All fibres of `π` have the dimension of the kernel, or they are empty.
  obtain ⟨A, -, hA, hfin, hdim⟩ := exists_finite_fibers hπ k (A := univ) (.const_prop True)
    fun z => by
      obtain h | ⟨g, -, hg⟩ := {y | y ∈ univ ∧ π y = z}.eq_empty_or_nonempty
      · rw [h, dimension_eq_bot_iff.2 rfl]
        exact bot_le
      · refine (dimension_mono fun y hy => ?_).trans ((dimension_smul hker g).trans hk).le
        exact ⟨g⁻¹ * y, by simp [MonoidHom.mem_ker, hy.2, ← hg], by simp⟩
  -- The dimension of `A` is positive, because the kernel does not have finite index.
  have hA₀ : ¬ L.dimension M A ≤ 0 := fun h => by
    obtain ⟨m, hm⟩ := exists_index_le L M G
    have h₁ : L.dimension M (univ : Set G) ≤ L.dimension M (π.ker : Set G) := by
      refine hdim.trans ((add_le_add_left h _).trans ?_)
      rw [zero_add, hk]
    have h₂ := (hm π.ker hker (le_antisymm (dimension_mono (subset_univ _)) h₁)).1
    rw [Subgroup.index_ker] at h₂
    exact hinf (Nat.finite_of_card_ne_zero h₂)
  have hAne : A.Nonempty := ne_empty_iff_nonempty.1 fun h => hA₀ (by
    rw [dimension_eq_bot_iff.2 h]
    exact bot_le)
  obtain ⟨d, -, hd⟩ := hN A hAne
  have hd₀ : 0 < d := Nat.pos_of_ne_zero fun h => hA₀ (by rw [hd, h]; rfl)
  -- So `A` contains the image of a box of positive dimension; we restrict to a line in this box.
  obtain ⟨a, b, g, hab, hg, hgA, hginj⟩ := exists_box_injOn hd
  obtain ⟨x, hx⟩ := nonempty_box hab
  let i : Fin d := ⟨0, hd₀⟩
  have hc : L.DefinableOver (univ : Set M) fun t => g (Function.update x i t) :=
    hg.comp (definableOver_update (.const_sort x) .id i)
  obtain ⟨p, q, -, hpq, -, h⟩ := exists_Ioo_injOn (hπ.comp hc) (hab i) fun y => by
    refine .of_injOn (f := fun t => g (Function.update x i t)) (fun t ht => ?_)
      (fun s hs t ht hst => ?_) (hfin y)
    · exact ⟨hgA ((update_mem_box_iff hx).2 ht.1), ht.2⟩
    · exact Function.update_injective x i
        (hginj ((update_mem_box_iff hx).2 hs.1) ((update_mem_box_iff hx).2 ht.1) hst)
  exact ⟨_, p, q, hc, hpq, h⟩

end P0109.General
